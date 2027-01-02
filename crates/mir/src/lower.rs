//! Proof Erasure (`erase`) and AST -> Bare-Metal MIR lowering.
//!
//! Strips all `spec fn`, `theorem`, `axiom`, `ghost` params/bindings,
//! contracts, `assert`/`assume`, and `proof { ... }` blocks.

use std::collections::HashMap;

use lexer::{IntBase, Interner, Symbol};
use parser::{
    AssignOp, BinOp, Block, ElseBranch, Expr, FnDecl, FnKind, Item, Pattern, Program, Stmt, UnaryOp,
};
use sema::{DefId, PtrWidth, SemaResult, Ty};

use crate::mir::{
    BasicBlock, BlockId, LocalId, MirBinOp, MirEnumDef, MirEnumId, MirFn, MirLocalDecl, MirProgram,
    MirStmt, MirStructDef, MirStructId, MirTy, MirUnaryOp, MirVariantDef, Operand, Rvalue,
    Terminator,
};

/// Erase all verification artifacts and lower executable `fn` / `sealed fn`
/// items into a bare-metal [`MirProgram`].
pub fn erase_and_lower(
    program: &Program,
    sema: &SemaResult,
    src: &str,
    interner: &Interner,
    ptr_width: PtrWidth,
) -> MirProgram {
    let structs: Vec<MirStructDef> = sema
        .symbols
        .structs
        .iter()
        .map(|s| MirStructDef {
            id: MirStructId(s.id.0),
            name: interner.resolve(s.name).to_string(),
            fields: s
                .fields
                .iter()
                .map(|f| {
                    (
                        interner.resolve(f.name).to_string(),
                        MirTy::from_sema(&f.ty, ptr_width),
                    )
                })
                .collect(),
        })
        .collect();

    let enums: Vec<MirEnumDef> = sema
        .symbols
        .enums
        .iter()
        .map(|e| {
            let layout = sema.symbols.enum_layout(e.id, ptr_width);
            MirEnumDef {
                id: MirEnumId(e.id.0),
                name: interner.resolve(e.name).to_string(),
                size: layout.as_ref().map(|l| l.size).unwrap_or(4),
                align: layout.as_ref().map(|l| l.align).unwrap_or(4),
                payload_size: layout.as_ref().map(|l| l.payload_size).unwrap_or(0),
                variants: e
                    .variants
                    .iter()
                    .map(|v| MirVariantDef {
                        name: interner.resolve(v.name).to_string(),
                        fields: v
                            .fields
                            .iter()
                            .map(|t| MirTy::from_sema(t, ptr_width))
                            .collect(),
                    })
                    .collect(),
            }
        })
        .collect();

    let mut functions = Vec::new();
    for item in &program.items {
        // Erase `spec fn`, `theorem`, `axiom`, `type`, `const` metadata.
        if let Item::Fn(f) = item
            && f.kind != FnKind::Spec
        {
            functions.push(lower_fn(f, sema, src, interner, ptr_width));
        }
    }
    MirProgram {
        ptr_width,
        structs,
        enums,
        functions,
    }
}

fn lower_fn(
    f: &FnDecl,
    sema: &SemaResult,
    src: &str,
    interner: &Interner,
    ptr_width: PtrWidth,
) -> MirFn {
    let sig = sema
        .symbols
        .fns
        .iter()
        .find(|s| s.name == f.name && s.span == f.span);

    let ret_sema_ty = sig.map(|s| s.ret.clone()).unwrap_or(Ty::Unit);
    let ret_ty = MirTy::from_sema(&ret_sema_ty, ptr_width);

    let mut builder = FnBuilder {
        sema,
        src,
        interner,
        ptr_width,
        ret_sema_ty: ret_sema_ty.clone(),
        ret_ty: ret_ty.clone(),
        locals: Vec::new(),
        blocks: Vec::new(),
        terminated: Vec::new(),
        current_bb: BlockId(0),
        scopes: vec![HashMap::new()],
        loop_stack: Vec::new(),
    };
    let entry = builder.new_block();
    builder.current_bb = entry;

    let mut params = Vec::new();
    if let Some(sig) = sig {
        for p in &sig.params {
            // Erase `ghost` parameters completely!
            if p.is_ghost {
                continue;
            }
            let mty = MirTy::from_sema(&p.ty, ptr_width);
            let pname = interner.resolve(p.name).to_string();
            let id = builder.alloc_local(pname, mty.clone());
            builder.bind_var(p.name, id);
            params.push((id, mty));
        }
    }

    let tail_op = builder.lower_block(&f.body, Some(&ret_sema_ty));
    if !builder.current_block_terminated() {
        if ret_ty == MirTy::Void {
            builder.terminate(Terminator::Return(None));
        } else if let Some(op) = tail_op {
            let op = builder.coerce_operand(op, ret_ty.clone());
            builder.terminate(Terminator::Return(Some(op)));
        } else {
            builder.terminate(Terminator::Unreachable);
        }
    }

    MirFn {
        name: interner.resolve(f.name).to_string(),
        params,
        ret_ty,
        locals: builder.locals,
        blocks: builder.blocks,
    }
}

struct LoopTargets {
    continue_bb: BlockId,
    break_bb: BlockId,
    has_break: bool,
}

struct FnBuilder<'a> {
    sema: &'a SemaResult,
    src: &'a str,
    interner: &'a Interner,
    ptr_width: PtrWidth,
    ret_sema_ty: Ty,
    ret_ty: MirTy,
    locals: Vec<MirLocalDecl>,
    blocks: Vec<BasicBlock>,
    terminated: Vec<bool>,
    current_bb: BlockId,
    scopes: Vec<HashMap<Symbol, LocalId>>,
    loop_stack: Vec<LoopTargets>,
}

impl<'a> FnBuilder<'a> {
    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            term: Terminator::Unreachable,
        });
        self.terminated.push(false);
        id
    }

    fn alloc_local(&mut self, name: String, ty: MirTy) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(MirLocalDecl { id, name, ty });
        id
    }

    fn alloc_temp(&mut self, ty: MirTy) -> LocalId {
        let n = self.locals.len();
        self.alloc_local(format!("_t{n}"), ty)
    }

    fn bind_var(&mut self, sym: Symbol, id: LocalId) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(sym, id);
        }
    }

    fn lookup_var(&self, sym: Symbol) -> Option<LocalId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.get(&sym) {
                return Some(id);
            }
        }
        None
    }

    fn emit(&mut self, stmt: MirStmt) {
        if !self.current_block_terminated() {
            self.blocks[self.current_bb.0 as usize].stmts.push(stmt);
        }
    }

    fn terminate(&mut self, term: Terminator) {
        if !self.current_block_terminated() {
            self.blocks[self.current_bb.0 as usize].term = term;
            self.terminated[self.current_bb.0 as usize] = true;
        }
    }

    fn current_block_terminated(&self) -> bool {
        self.terminated[self.current_bb.0 as usize]
    }

    fn operand_ty(&self, op: &Operand) -> MirTy {
        match op {
            Operand::Local(id) => self.locals[id.0 as usize].ty.clone(),
            Operand::ConstInt { ty, .. } => ty.clone(),
            Operand::ConstBool(_) => MirTy::Bool,
            Operand::Unit => MirTy::Void,
        }
    }

    fn coerce_operand(&mut self, op: Operand, to: MirTy) -> Operand {
        let from = self.operand_ty(&op);
        if from == to || to == MirTy::Void {
            return op;
        }
        match op {
            Operand::ConstInt { value, .. } if matches!(to, MirTy::Int { .. }) => {
                Operand::ConstInt { value, ty: to }
            }
            _ => {
                let dst = self.alloc_temp(to.clone());
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::Cast {
                        operand: op,
                        from,
                        to,
                    },
                ));
                Operand::Local(dst)
            }
        }
    }

    fn expr_mir_ty(&self, expr: &Expr) -> MirTy {
        self.sema
            .expr_types
            .get(&expr.id())
            .map(|ty| MirTy::from_sema(ty, self.ptr_width))
            .unwrap_or(MirTy::Int {
                signed: false,
                bits: 64,
            })
    }

    fn is_memory_place(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Unary {
                op: UnaryOp::Deref, ..
            }
            | Expr::Index { .. } => true,
            Expr::FieldAccess { target, .. } | Expr::TupleIndex { target, .. } => {
                matches!(self.sema.expr_types.get(&target.id()), Some(Ty::Ref { .. }))
                    || self.is_memory_place(target)
            }
            _ => false,
        }
    }

    fn lower_block(&mut self, block: &Block, target_ty: Option<&Ty>) -> Option<Operand> {
        self.scopes.push(HashMap::new());
        let mut diverged = false;
        for stmt in &block.stmts {
            if self.lower_stmt(stmt) || self.current_block_terminated() {
                diverged = true;
                break;
            }
        }
        let result = if diverged || self.current_block_terminated() {
            None
        } else {
            block.tail.as_deref().map(|e| match target_ty {
                Some(t) => self.lower_expr_as(e, t),
                None => self.lower_expr(e),
            })
        };
        self.scopes.pop();
        result
    }

    /// Lower a statement. Returns `true` if the block has now terminated (`return`/`break`/`continue`).
    fn lower_stmt(&mut self, stmt: &Stmt) -> bool {
        match stmt {
            Stmt::Let {
                is_ghost,
                name,
                value,
                span,
                ..
            } => {
                // Proof erasure: `ghost let` disappears completely!
                if *is_ghost {
                    return false;
                }
                let local_sema_ty = self
                    .sema
                    .locals
                    .iter()
                    .find(|l| l.name == *name && l.span == *span)
                    .map(|l| l.ty.clone());
                let val_op = match &local_sema_ty {
                    Some(t) => self.lower_expr_as(value, t),
                    None => self.lower_expr(value),
                };
                if self.current_block_terminated() {
                    return true;
                }
                let ty = local_sema_ty
                    .as_ref()
                    .map(|t| MirTy::from_sema(t, self.ptr_width))
                    .unwrap_or_else(|| self.expr_mir_ty(value));
                let val_op = self.coerce_operand(val_op, ty.clone());
                if let Some(sym) = *name {
                    let local = self.alloc_local(self.interner.resolve(sym).to_string(), ty);
                    self.emit(MirStmt::Assign(local, Rvalue::Use(val_op)));
                    self.bind_var(sym, local);
                }
                false
            }
            // Proof erasure: `assert` and `assume` disappear completely!
            Stmt::Assert { .. } | Stmt::Assume { .. } | Stmt::Error { .. } => false,

            Stmt::Return { value, .. } => {
                let ret_sema = self.ret_sema_ty.clone();
                let op = value.as_ref().map(|e| self.lower_expr_as(e, &ret_sema));
                if self.current_block_terminated() {
                    return true;
                }
                let ret_op = if self.ret_ty == MirTy::Void {
                    None
                } else {
                    let ret_ty = self.ret_ty.clone();
                    op.map(|o| self.coerce_operand(o, ret_ty))
                };
                self.terminate(Terminator::Return(ret_op));
                true
            }
            Stmt::Break { .. } => {
                if let Some(loop_t) = self.loop_stack.last_mut() {
                    loop_t.has_break = true;
                    let break_bb = loop_t.break_bb;
                    self.terminate(Terminator::Goto(break_bb));
                }
                true
            }
            Stmt::Continue { .. } => {
                if let Some(loop_t) = self.loop_stack.last() {
                    let continue_bb = loop_t.continue_bb;
                    self.terminate(Terminator::Goto(continue_bb));
                }
                true
            }
            Stmt::Expr { expr, .. } => {
                let _ = self.lower_expr(expr);
                self.current_block_terminated()
            }
        }
    }

    /// Lower `expr` with an expected target semantic type `target_ty`, applying
    /// array-to-slice unsizing coercion (`&[T; N]` / `&mut [T; N]` -> `&[T]` / `&mut [T]`)
    /// and propagating `target_ty` into blocks, `if` branches, and aggregates.
    fn lower_expr_as(&mut self, expr: &Expr, target_ty: &Ty) -> Operand {
        match expr {
            Expr::If { .. }
            | Expr::Match { .. }
            | Expr::Block { .. }
            | Expr::UnsafeBlock { .. }
            | Expr::Tuple { .. }
            | Expr::Array { .. }
            | Expr::ArrayRepeat { .. } => {
                let op = self.lower_expr_with_target(expr, Some(target_ty));
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                self.coerce_operand(op, MirTy::from_sema(target_ty, self.ptr_width))
            }
            _ => {
                let op = self.lower_expr(expr);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                if let (
                    Some(Ty::Ref {
                        inner: src_inner, ..
                    }),
                    Ty::Ref {
                        inner: dst_inner, ..
                    },
                ) = (self.sema.expr_types.get(&expr.id()), target_ty)
                    && let (Ty::Array(_, len), Ty::Slice(_)) =
                        (src_inner.as_ref(), dst_inner.as_ref())
                {
                    let dst = self.alloc_temp(MirTy::Slice);
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::MakeSlice {
                            data_ptr: op,
                            len: Operand::ConstInt {
                                value: *len as i128,
                                ty: MirTy::usize(self.ptr_width),
                            },
                        },
                    ));
                    return Operand::Local(dst);
                }
                self.coerce_operand(op, MirTy::from_sema(target_ty, self.ptr_width))
            }
        }
    }

    fn lower_expr(&mut self, expr: &Expr) -> Operand {
        self.lower_expr_with_target(expr, None)
    }

    /// Lower a place expression to a `MirTy::Ptr` address pointing to its storage.
    fn lower_place_addr(&mut self, place: &Expr) -> Operand {
        match place {
            Expr::Path { segments, .. } if segments.len() == 1 => {
                if let Some(id) = self.lookup_var(segments[0]) {
                    let dst = self.alloc_temp(MirTy::Ptr);
                    self.emit(MirStmt::Assign(dst, Rvalue::AddrOf(id)));
                    return Operand::Local(dst);
                }
                Operand::Unit
            }

            Expr::Unary {
                op: UnaryOp::Deref,
                operand,
                ..
            } => {
                let op = self.lower_expr(operand);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                if self.operand_ty(&op) == MirTy::Slice {
                    let dst = self.alloc_temp(MirTy::Ptr);
                    self.emit(MirStmt::Assign(dst, Rvalue::SlicePtr(op)));
                    Operand::Local(dst)
                } else {
                    op
                }
            }

            Expr::FieldAccess { target, field, .. } => {
                let target_sema = self.sema.expr_types.get(&target.id()).cloned();
                let (base_ptr, struct_sema) = match &target_sema {
                    Some(Ty::Ref { inner, .. }) => {
                        let ptr = self.lower_expr(target);
                        (ptr, inner.as_ref().clone())
                    }
                    Some(other) => {
                        let ptr = self.lower_place_addr(target);
                        (ptr, other.clone())
                    }
                    None => (self.lower_place_addr(target), Ty::Error),
                };
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                if let Ty::Struct(sid) = struct_sema {
                    let field_idx = self.sema.symbols.structs[sid.0 as usize]
                        .fields
                        .iter()
                        .position(|f| f.name == *field)
                        .unwrap_or(0);
                    let dst = self.alloc_temp(MirTy::Ptr);
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::FieldAddr {
                            base: base_ptr,
                            container_ty: MirTy::Struct(MirStructId(sid.0)),
                            idx: field_idx as u32,
                        },
                    ));
                    Operand::Local(dst)
                } else {
                    base_ptr
                }
            }

            Expr::TupleIndex { target, index, .. } => {
                let target_sema = self.sema.expr_types.get(&target.id()).cloned();
                let (base_ptr, container_ty) = match &target_sema {
                    Some(Ty::Ref { inner, .. }) => {
                        let ptr = self.lower_expr(target);
                        (ptr, MirTy::from_sema(inner, self.ptr_width))
                    }
                    Some(other) => {
                        let ptr = self.lower_place_addr(target);
                        (ptr, MirTy::from_sema(other, self.ptr_width))
                    }
                    None => (self.lower_place_addr(target), self.expr_mir_ty(target)),
                };
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let dst = self.alloc_temp(MirTy::Ptr);
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::FieldAddr {
                        base: base_ptr,
                        container_ty,
                        idx: *index,
                    },
                ));
                Operand::Local(dst)
            }

            Expr::Index { target, index, .. } => {
                let target_sema = self.sema.expr_types.get(&target.id()).cloned();
                let (base_ptr, elem_ty) = match &target_sema {
                    Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                        Ty::Slice(elem) => {
                            let slice_op = self.lower_expr(target);
                            if self.current_block_terminated() {
                                return Operand::Unit;
                            }
                            let ptr_tmp = self.alloc_temp(MirTy::Ptr);
                            self.emit(MirStmt::Assign(ptr_tmp, Rvalue::SlicePtr(slice_op)));
                            (
                                Operand::Local(ptr_tmp),
                                MirTy::from_sema(elem, self.ptr_width),
                            )
                        }
                        Ty::Array(elem, _) => {
                            let ptr = self.lower_expr(target);
                            (ptr, MirTy::from_sema(elem, self.ptr_width))
                        }
                        _ => (self.lower_expr(target), self.expr_mir_ty(place)),
                    },
                    Some(Ty::Array(elem, _)) | Some(Ty::Slice(elem)) => {
                        let ptr = self.lower_place_addr(target);
                        (ptr, MirTy::from_sema(elem, self.ptr_width))
                    }
                    _ => (self.lower_place_addr(target), self.expr_mir_ty(place)),
                };
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let idx_op = self.lower_expr(index);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let idx_op = self.coerce_operand(idx_op, MirTy::usize(self.ptr_width));
                let dst = self.alloc_temp(MirTy::Ptr);
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::IndexAddr {
                        base: base_ptr,
                        index: idx_op,
                        elem_ty,
                    },
                ));
                Operand::Local(dst)
            }

            // Rvalue spill fallback (e.g., `&[1, 2, 3]`, `&Point { .. }`, `make_arr()[i]`).
            _ => {
                let val = self.lower_expr(place);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let val_ty = self.operand_ty(&val);
                let spill = self.alloc_temp(val_ty);
                self.emit(MirStmt::Assign(spill, Rvalue::Use(val)));
                let ptr = self.alloc_temp(MirTy::Ptr);
                self.emit(MirStmt::Assign(ptr, Rvalue::AddrOf(spill)));
                Operand::Local(ptr)
            }
        }
    }

    fn lower_subslice(
        &mut self,
        target: &Expr,
        start: Option<&Expr>,
        end: Option<&Expr>,
    ) -> Operand {
        let usize_ty = MirTy::usize(self.ptr_width);
        let target_sema = self.sema.expr_types.get(&target.id()).cloned();

        let (base_ptr, orig_len, elem_ty) = match &target_sema {
            Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                Ty::Slice(elem) => {
                    let slice_op = self.lower_expr(target);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    let ptr_tmp = self.alloc_temp(MirTy::Ptr);
                    self.emit(MirStmt::Assign(ptr_tmp, Rvalue::SlicePtr(slice_op.clone())));
                    let len_tmp = self.alloc_temp(usize_ty.clone());
                    self.emit(MirStmt::Assign(len_tmp, Rvalue::SliceLen(slice_op)));
                    (
                        Operand::Local(ptr_tmp),
                        Operand::Local(len_tmp),
                        MirTy::from_sema(elem, self.ptr_width),
                    )
                }
                Ty::Array(elem, n) => {
                    let ptr = self.lower_expr(target);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    (
                        ptr,
                        Operand::ConstInt {
                            value: *n as i128,
                            ty: usize_ty.clone(),
                        },
                        MirTy::from_sema(elem, self.ptr_width),
                    )
                }
                _ => return Operand::Unit,
            },
            Some(Ty::Array(elem, n)) => {
                let ptr = self.lower_place_addr(target);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                (
                    ptr,
                    Operand::ConstInt {
                        value: *n as i128,
                        ty: usize_ty.clone(),
                    },
                    MirTy::from_sema(elem, self.ptr_width),
                )
            }
            Some(Ty::Slice(elem)) => {
                if let Expr::Unary {
                    op: UnaryOp::Deref,
                    operand: inner_s,
                    ..
                } = target
                {
                    let slice_op = self.lower_expr(inner_s);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    let ptr_tmp = self.alloc_temp(MirTy::Ptr);
                    self.emit(MirStmt::Assign(ptr_tmp, Rvalue::SlicePtr(slice_op.clone())));
                    let len_tmp = self.alloc_temp(usize_ty.clone());
                    self.emit(MirStmt::Assign(len_tmp, Rvalue::SliceLen(slice_op)));
                    (
                        Operand::Local(ptr_tmp),
                        Operand::Local(len_tmp),
                        MirTy::from_sema(elem, self.ptr_width),
                    )
                } else {
                    return Operand::Unit;
                }
            }
            _ => return Operand::Unit,
        };

        let lo_op = match start {
            Some(s) => {
                let v = self.lower_expr(s);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                self.coerce_operand(v, usize_ty.clone())
            }
            None => Operand::ConstInt {
                value: 0,
                ty: usize_ty.clone(),
            },
        };

        let hi_op = match end {
            Some(e) => {
                let v = self.lower_expr(e);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                self.coerce_operand(v, usize_ty.clone())
            }
            None => orig_len,
        };

        let sub_ptr = self.alloc_temp(MirTy::Ptr);
        self.emit(MirStmt::Assign(
            sub_ptr,
            Rvalue::IndexAddr {
                base: base_ptr,
                index: lo_op.clone(),
                elem_ty,
            },
        ));

        let sub_len = self.alloc_temp(usize_ty.clone());
        self.emit(MirStmt::Assign(
            sub_len,
            Rvalue::Binary {
                op: MirBinOp::Sub,
                lhs: hi_op,
                rhs: lo_op,
                ty: usize_ty,
                no_wrap: true,
            },
        ));

        let dst = self.alloc_temp(MirTy::Slice);
        self.emit(MirStmt::Assign(
            dst,
            Rvalue::MakeSlice {
                data_ptr: Operand::Local(sub_ptr),
                len: Operand::Local(sub_len),
            },
        ));
        Operand::Local(dst)
    }

    fn lower_expr_with_target(&mut self, expr: &Expr, target_ty: Option<&Ty>) -> Operand {
        let ty = target_ty
            .map(|t| MirTy::from_sema(t, self.ptr_width))
            .unwrap_or_else(|| self.expr_mir_ty(expr));

        match expr {
            Expr::IntLit { base, span, .. } => {
                let value = parse_int_lit_i128(self.src, *span, *base);
                Operand::ConstInt { value, ty }
            }
            Expr::BoolLit { value, .. } => Operand::ConstBool(*value),
            Expr::ByteLit { value, .. } => Operand::ConstInt {
                value: *value as i128,
                ty: MirTy::Int {
                    signed: false,
                    bits: 8,
                },
            },
            Expr::CharLit { value, .. } => Operand::ConstInt {
                value: *value as u32 as i128,
                ty: MirTy::Int {
                    signed: false,
                    bits: 32,
                },
            },
            Expr::Unit { .. } => Operand::Unit,

            // Proof erasure: `proof { ... }` evaluates to `()` with zero emitted code!
            Expr::ProofBlock { .. } => Operand::Unit,

            Expr::Path { id, segments, .. } => {
                if let Some(&DefId::Variant(eid, v_idx)) = self.sema.expr_defs.get(id) {
                    let mir_eid = MirEnumId(eid.0);
                    let dst = self.alloc_temp(MirTy::Enum(mir_eid));
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::AggregateEnum {
                            enum_id: mir_eid,
                            variant_idx: v_idx,
                            fields: Vec::new(),
                        },
                    ));
                    Operand::Local(dst)
                } else if segments.len() == 1
                    && let Some(local_id) = self.lookup_var(segments[0])
                {
                    Operand::Local(local_id)
                } else {
                    Operand::Unit
                }
            }

            Expr::Unary { op, operand, .. } => match op {
                UnaryOp::Neg => {
                    if let Expr::IntLit { base, span, .. } = operand.as_ref() {
                        let value = parse_int_lit_i128(self.src, *span, *base);
                        return Operand::ConstInt { value: -value, ty };
                    }
                    let v = self.lower_expr(operand);
                    let v = self.coerce_operand(v, ty.clone());
                    let dst = self.alloc_temp(ty.clone());
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::Unary {
                            op: MirUnaryOp::Neg,
                            operand: v,
                            ty,
                        },
                    ));
                    Operand::Local(dst)
                }
                UnaryOp::Not => {
                    let v = self.lower_expr(operand);
                    let v = self.coerce_operand(v, ty.clone());
                    let dst = self.alloc_temp(ty.clone());
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::Unary {
                            op: MirUnaryOp::Not,
                            operand: v,
                            ty,
                        },
                    ));
                    Operand::Local(dst)
                }
                UnaryOp::Deref => {
                    let ptr = self.lower_expr(operand);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    if ty == MirTy::Void {
                        return Operand::Unit;
                    }
                    let dst = self.alloc_temp(ty.clone());
                    self.emit(MirStmt::Assign(dst, Rvalue::LoadPtr { ptr, ty }));
                    Operand::Local(dst)
                }
                UnaryOp::Ref | UnaryOp::RefMut => {
                    // Sub-slicing: `&base[lo..hi]` / `&mut base[lo..hi]`.
                    if let Expr::Index { target, index, .. } = operand.as_ref()
                        && let Expr::Range { start, end, .. } = index.as_ref()
                    {
                        return self.lower_subslice(target, start.as_deref(), end.as_deref());
                    }
                    // Slice reborrow `&*xs` / `&mut *xs` preserves the `{ ptr, len }` fat pointer.
                    if let Expr::Unary {
                        op: UnaryOp::Deref,
                        operand: inner,
                        ..
                    } = operand.as_ref()
                        && self.expr_mir_ty(inner) == MirTy::Slice
                    {
                        return self.lower_expr(inner);
                    }
                    self.lower_place_addr(operand)
                }
            },

            Expr::Binary { op, lhs, rhs, .. } => {
                // Short-circuit `&&` and `||` via explicit CFG blocks.
                if matches!(op, BinOp::And | BinOp::Or) {
                    return self.lower_short_circuit(*op, lhs, rhs);
                }
                let l = self.lower_expr(lhs);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let r = self.lower_expr(rhs);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let op_ty = if matches!(op, BinOp::Shl | BinOp::Shr) {
                    self.expr_mir_ty(lhs)
                } else {
                    match (
                        self.sema.expr_types.get(&lhs.id()),
                        self.sema.expr_types.get(&rhs.id()),
                    ) {
                        (Some(Ty::IntVar), Some(rt)) if !matches!(rt, Ty::IntVar | Ty::Error) => {
                            MirTy::from_sema(rt, self.ptr_width)
                        }
                        _ => self.expr_mir_ty(lhs),
                    }
                };
                let l = self.coerce_operand(l, op_ty.clone());
                let r = self.coerce_operand(r, op_ty.clone());
                let mop = match op {
                    BinOp::Add => MirBinOp::Add,
                    BinOp::Sub => MirBinOp::Sub,
                    BinOp::Mul => MirBinOp::Mul,
                    BinOp::Div => MirBinOp::Div,
                    BinOp::Rem => MirBinOp::Rem,
                    BinOp::BitAnd => MirBinOp::BitAnd,
                    BinOp::BitOr => MirBinOp::BitOr,
                    BinOp::BitXor => MirBinOp::BitXor,
                    BinOp::Shl => MirBinOp::Shl,
                    BinOp::Shr => MirBinOp::Shr,
                    BinOp::Eq => MirBinOp::Eq,
                    BinOp::Ne => MirBinOp::Ne,
                    BinOp::Lt => MirBinOp::Lt,
                    BinOp::Le => MirBinOp::Le,
                    BinOp::Gt => MirBinOp::Gt,
                    BinOp::Ge => MirBinOp::Ge,
                    _ => unreachable!("spec/logical op erased or handled above"),
                };
                // Unit-only enum `==` / `!=` lowers via `EnumTag` comparison.
                if matches!(mop, MirBinOp::Eq | MirBinOp::Ne)
                    && let MirTy::Enum(mir_eid) = op_ty
                {
                    let u32_ty = MirTy::Int {
                        signed: false,
                        bits: 32,
                    };
                    let l_tag = self.alloc_temp(u32_ty.clone());
                    self.emit(MirStmt::Assign(
                        l_tag,
                        Rvalue::EnumTag {
                            base: l,
                            enum_id: mir_eid,
                        },
                    ));
                    let r_tag = self.alloc_temp(u32_ty.clone());
                    self.emit(MirStmt::Assign(
                        r_tag,
                        Rvalue::EnumTag {
                            base: r,
                            enum_id: mir_eid,
                        },
                    ));
                    let dst = self.alloc_temp(MirTy::Bool);
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::Binary {
                            op: mop,
                            lhs: Operand::Local(l_tag),
                            rhs: Operand::Local(r_tag),
                            ty: u32_ty,
                            no_wrap: false,
                        },
                    ));
                    return Operand::Local(dst);
                }
                let res_ty = if matches!(
                    mop,
                    MirBinOp::Eq
                        | MirBinOp::Ne
                        | MirBinOp::Lt
                        | MirBinOp::Le
                        | MirBinOp::Gt
                        | MirBinOp::Ge
                ) {
                    MirTy::Bool
                } else {
                    op_ty.clone()
                };
                let dst = self.alloc_temp(res_ty);
                // Verified arithmetic carries `no_wrap = true` (`nuw`/`nsw` in LLVM IR).
                let no_wrap = matches!(mop, MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul);
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::Binary {
                        op: mop,
                        lhs: l,
                        rhs: r,
                        ty: op_ty,
                        no_wrap,
                    },
                ));
                Operand::Local(dst)
            }

            Expr::Cast { expr: inner, .. } => {
                let from = self.expr_mir_ty(inner);
                let v = self.lower_expr(inner);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let dst = self.alloc_temp(ty.clone());
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::Cast {
                        operand: v,
                        from,
                        to: ty,
                    },
                ));
                Operand::Local(dst)
            }

            Expr::Assign {
                op, target, value, ..
            } => {
                let target_sema = self.sema.expr_types.get(&target.id()).cloned();
                let val_op = if matches!(op, AssignOp::ShlAssign | AssignOp::ShrAssign) {
                    self.lower_expr(value)
                } else if let Some(t) = &target_sema {
                    self.lower_expr_as(value, t)
                } else {
                    self.lower_expr(value)
                };
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let target_ty = self.expr_mir_ty(target);
                let val_op = self.coerce_operand(val_op, target_ty.clone());

                match target.as_ref() {
                    Expr::Path { segments, .. } if segments.len() == 1 => {
                        if let Some(local) = self.lookup_var(segments[0]) {
                            let local_ty = self.locals[local.0 as usize].ty.clone();
                            let val_op = self.coerce_operand(val_op, local_ty.clone());
                            if *op == AssignOp::Assign {
                                self.emit(MirStmt::Assign(local, Rvalue::Use(val_op)));
                            } else {
                                let mop = assign_to_binop(*op);
                                let no_wrap =
                                    matches!(mop, MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul);
                                let tmp = self.alloc_temp(local_ty.clone());
                                self.emit(MirStmt::Assign(
                                    tmp,
                                    Rvalue::Binary {
                                        op: mop,
                                        lhs: Operand::Local(local),
                                        rhs: val_op,
                                        ty: local_ty,
                                        no_wrap,
                                    },
                                ));
                                self.emit(MirStmt::Assign(local, Rvalue::Use(Operand::Local(tmp))));
                            }
                        }
                    }
                    _ => {
                        let ptr = self.lower_place_addr(target);
                        if self.current_block_terminated() {
                            return Operand::Unit;
                        }
                        if *op == AssignOp::Assign {
                            self.emit(MirStmt::StorePtr {
                                ptr,
                                val: val_op,
                                ty: target_ty,
                            });
                        } else {
                            let mop = assign_to_binop(*op);
                            let no_wrap =
                                matches!(mop, MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul);
                            let old_tmp = self.alloc_temp(target_ty.clone());
                            self.emit(MirStmt::Assign(
                                old_tmp,
                                Rvalue::LoadPtr {
                                    ptr: ptr.clone(),
                                    ty: target_ty.clone(),
                                },
                            ));
                            let new_tmp = self.alloc_temp(target_ty.clone());
                            self.emit(MirStmt::Assign(
                                new_tmp,
                                Rvalue::Binary {
                                    op: mop,
                                    lhs: Operand::Local(old_tmp),
                                    rhs: val_op,
                                    ty: target_ty.clone(),
                                    no_wrap,
                                },
                            ));
                            self.emit(MirStmt::StorePtr {
                                ptr,
                                val: Operand::Local(new_tmp),
                                ty: target_ty,
                            });
                        }
                    }
                }
                Operand::Unit
            }

            Expr::Tuple { elems, .. } => {
                let effective_sema = target_ty
                    .cloned()
                    .or_else(|| self.sema.expr_types.get(&expr.id()).cloned());
                let elem_sema_tys = match &effective_sema {
                    Some(Ty::Tuple(es)) => Some(es.as_slice()),
                    _ => None,
                };
                let mut lowered = Vec::with_capacity(elems.len());
                for (i, e) in elems.iter().enumerate() {
                    let op = match elem_sema_tys.and_then(|es| es.get(i)) {
                        Some(et) => self.lower_expr_as(e, et),
                        None => self.lower_expr(e),
                    };
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    lowered.push(op);
                }
                let tuple_ty = MirTy::Tuple(lowered.iter().map(|o| self.operand_ty(o)).collect());
                let dst = self.alloc_temp(tuple_ty.clone());
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::AggregateTuple {
                        elems: lowered,
                        ty: tuple_ty,
                    },
                ));
                Operand::Local(dst)
            }

            Expr::Array { elems, .. } => {
                let effective_sema = target_ty
                    .cloned()
                    .or_else(|| self.sema.expr_types.get(&expr.id()).cloned());
                let elem_sema = match &effective_sema {
                    Some(Ty::Array(e, _) | Ty::Slice(e)) => Some(e.as_ref()),
                    _ => None,
                };
                let mut lowered = Vec::with_capacity(elems.len());
                for e in elems {
                    let op = match elem_sema {
                        Some(et) => self.lower_expr_as(e, et),
                        None => self.lower_expr(e),
                    };
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    lowered.push(op);
                }
                let arr_ty = match elem_sema {
                    Some(et) => MirTy::Array(
                        Box::new(MirTy::from_sema(et, self.ptr_width)),
                        elems.len() as u64,
                    ),
                    None => ty,
                };
                let dst = self.alloc_temp(arr_ty.clone());
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::AggregateArray {
                        elems: lowered,
                        ty: arr_ty,
                    },
                ));
                Operand::Local(dst)
            }

            Expr::ArrayRepeat { value, .. } => {
                let effective_sema = target_ty
                    .cloned()
                    .or_else(|| self.sema.expr_types.get(&expr.id()).cloned());
                let (elem_sema, len) = match &effective_sema {
                    Some(Ty::Array(e, n)) => (Some(e.as_ref()), *n),
                    _ => match self.sema.expr_types.get(&expr.id()) {
                        Some(Ty::Array(e, n)) => (Some(e.as_ref()), *n),
                        _ => (None, 0),
                    },
                };
                let val = match elem_sema {
                    Some(et) => self.lower_expr_as(value, et),
                    None => self.lower_expr(value),
                };
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let elem_mir_ty = elem_sema
                    .map(|et| MirTy::from_sema(et, self.ptr_width))
                    .unwrap_or_else(|| self.operand_ty(&val));
                let arr_ty = MirTy::Array(Box::new(elem_mir_ty), len);
                let dst = self.alloc_temp(arr_ty.clone());
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::ArrayRepeat {
                        val,
                        len,
                        ty: arr_ty,
                    },
                ));
                Operand::Local(dst)
            }

            Expr::StructLit {
                segments, fields, ..
            } => {
                let Some(sym) = segments.first().copied() else {
                    return Operand::Unit;
                };
                let Some(&(DefId::Struct(sid), _)) = self.sema.symbols.top_level.get(&sym) else {
                    return Operand::Unit;
                };
                let sdef = &self.sema.symbols.structs[sid.0 as usize];
                let mut packed: Vec<Option<Operand>> = vec![None; sdef.fields.len()];
                // Evaluate field expressions in source order, pack in declaration order.
                for f in fields {
                    if let Some((decl_idx, def_f)) = sdef
                        .fields
                        .iter()
                        .enumerate()
                        .find(|(_, df)| df.name == f.name)
                    {
                        let val = self.lower_expr_as(&f.value, &def_f.ty);
                        if self.current_block_terminated() {
                            return Operand::Unit;
                        }
                        packed[decl_idx] = Some(val);
                    }
                }
                let ordered: Vec<Operand> = packed
                    .into_iter()
                    .map(|o| o.unwrap_or(Operand::Unit))
                    .collect();
                let mir_sid = MirStructId(sid.0);
                let dst = self.alloc_temp(MirTy::Struct(mir_sid));
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::AggregateStruct {
                        struct_id: mir_sid,
                        fields: ordered,
                    },
                ));
                Operand::Local(dst)
            }

            Expr::Index { .. } => {
                let ptr = self.lower_place_addr(expr);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                if ty == MirTy::Void {
                    return Operand::Unit;
                }
                let dst = self.alloc_temp(ty.clone());
                self.emit(MirStmt::Assign(dst, Rvalue::LoadPtr { ptr, ty }));
                Operand::Local(dst)
            }

            Expr::FieldAccess { target, field, .. } => {
                let target_sema = self.sema.expr_types.get(&target.id()).cloned();
                let is_ref = matches!(target_sema, Some(Ty::Ref { .. }));
                if is_ref || self.is_memory_place(target) {
                    let ptr = self.lower_place_addr(expr);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    if ty == MirTy::Void {
                        return Operand::Unit;
                    }
                    let dst = self.alloc_temp(ty.clone());
                    self.emit(MirStmt::Assign(dst, Rvalue::LoadPtr { ptr, ty }));
                    Operand::Local(dst)
                } else {
                    let base = self.lower_expr(target);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    if ty == MirTy::Void {
                        return Operand::Unit;
                    }
                    let field_idx = match target_sema {
                        Some(Ty::Struct(sid)) => self.sema.symbols.structs[sid.0 as usize]
                            .fields
                            .iter()
                            .position(|f| f.name == *field)
                            .unwrap_or(0) as u32,
                        _ => 0,
                    };
                    let dst = self.alloc_temp(ty);
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::Field {
                            base,
                            idx: field_idx,
                        },
                    ));
                    Operand::Local(dst)
                }
            }

            Expr::TupleIndex { target, index, .. } => {
                let target_sema = self.sema.expr_types.get(&target.id()).cloned();
                let is_ref = matches!(target_sema, Some(Ty::Ref { .. }));
                if is_ref || self.is_memory_place(target) {
                    let ptr = self.lower_place_addr(expr);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    if ty == MirTy::Void {
                        return Operand::Unit;
                    }
                    let dst = self.alloc_temp(ty.clone());
                    self.emit(MirStmt::Assign(dst, Rvalue::LoadPtr { ptr, ty }));
                    Operand::Local(dst)
                } else {
                    let base = self.lower_expr(target);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    if ty == MirTy::Void {
                        return Operand::Unit;
                    }
                    let dst = self.alloc_temp(ty);
                    self.emit(MirStmt::Assign(dst, Rvalue::Field { base, idx: *index }));
                    Operand::Local(dst)
                }
            }

            Expr::Call { callee, args, .. } => {
                // Tuple enum variant constructor `Enum::Variant(a1, ...)`.
                if let Some(&DefId::Variant(eid, v_idx)) = self.sema.expr_defs.get(&callee.id()) {
                    let field_tys = self.sema.symbols.enums[eid.0 as usize].variants
                        [v_idx as usize]
                        .fields
                        .clone();
                    let mut lowered_fields = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        let op = match field_tys.get(i) {
                            Some(fty) => self.lower_expr_as(a, fty),
                            None => self.lower_expr(a),
                        };
                        if self.current_block_terminated() {
                            return Operand::Unit;
                        }
                        lowered_fields.push(op);
                    }
                    let mir_eid = MirEnumId(eid.0);
                    let dst = self.alloc_temp(MirTy::Enum(mir_eid));
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::AggregateEnum {
                            enum_id: mir_eid,
                            variant_idx: v_idx,
                            fields: lowered_fields,
                        },
                    ));
                    return Operand::Local(dst);
                }

                let callee_name = match callee.as_ref() {
                    Expr::Path { segments, .. } if segments.len() == 1 => {
                        self.interner.resolve(segments[0]).to_string()
                    }
                    _ => "<unknown>".to_string(),
                };
                // Filter out ghost arguments during erasure.
                let sig = self
                    .sema
                    .symbols
                    .fns
                    .iter()
                    .find(|s| self.interner.resolve(s.name) == callee_name);
                let mut lowered_args = Vec::new();
                for (i, a) in args.iter().enumerate() {
                    let param = sig.and_then(|s| s.params.get(i));
                    let is_ghost = param.map(|p| p.is_ghost).unwrap_or(false);
                    if !is_ghost {
                        let arg_op = match param {
                            Some(p) => self.lower_expr_as(a, &p.ty),
                            None => self.lower_expr(a),
                        };
                        if self.current_block_terminated() {
                            return Operand::Unit;
                        }
                        lowered_args.push(arg_op);
                    }
                }
                let call_ret_ty = self.expr_mir_ty(expr);
                let dst = self.alloc_temp(call_ret_ty.clone());
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::Call {
                        callee: callee_name,
                        args: lowered_args,
                        ret_ty: call_ret_ty.clone(),
                    },
                ));
                if call_ret_ty == MirTy::Void {
                    Operand::Unit
                } else {
                    Operand::Local(dst)
                }
            }

            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let m = self.interner.resolve(*method);
                if m == "len" && args.is_empty() {
                    let recv_sema = self.sema.expr_types.get(&receiver.id()).cloned();
                    match recv_sema {
                        Some(Ty::Array(_, n)) => {
                            let _ = self.lower_expr(receiver);
                            if self.current_block_terminated() {
                                return Operand::Unit;
                            }
                            return Operand::ConstInt {
                                value: n as i128,
                                ty: MirTy::usize(self.ptr_width),
                            };
                        }
                        Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                            Ty::Array(_, n) => {
                                let _ = self.lower_expr(receiver);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                return Operand::ConstInt {
                                    value: *n as i128,
                                    ty: MirTy::usize(self.ptr_width),
                                };
                            }
                            Ty::Slice(_) | Ty::Str => {
                                let recv = self.lower_expr(receiver);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                let dst = self.alloc_temp(MirTy::usize(self.ptr_width));
                                self.emit(MirStmt::Assign(dst, Rvalue::SliceLen(recv)));
                                return Operand::Local(dst);
                            }
                            _ => {}
                        },
                        Some(Ty::Slice(_)) => {
                            if let Expr::Unary {
                                op: UnaryOp::Deref,
                                operand,
                                ..
                            } = receiver.as_ref()
                            {
                                let recv = self.lower_expr(operand);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                let dst = self.alloc_temp(MirTy::usize(self.ptr_width));
                                self.emit(MirStmt::Assign(dst, Rvalue::SliceLen(recv)));
                                return Operand::Local(dst);
                            }
                        }
                        _ => {}
                    }
                }

                let recv = self.lower_expr(receiver);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                if matches!(m, "wrapping_add" | "wrapping_sub" | "wrapping_mul") && args.len() == 1
                {
                    let rhs = self.lower_expr(&args[0]);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    let recv = self.coerce_operand(recv, ty.clone());
                    let rhs = self.coerce_operand(rhs, ty.clone());
                    let mop = match m {
                        "wrapping_add" => MirBinOp::Add,
                        "wrapping_sub" => MirBinOp::Sub,
                        "wrapping_mul" => MirBinOp::Mul,
                        _ => unreachable!(),
                    };
                    let dst = self.alloc_temp(ty.clone());
                    // Explicit wrapping intrinsic: `no_wrap = false` (modular hardware arithmetic).
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::Binary {
                            op: mop,
                            lhs: recv,
                            rhs,
                            ty,
                            no_wrap: false,
                        },
                    ));
                    return Operand::Local(dst);
                }
                Operand::Unit
            }

            Expr::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                let cond_op = self.lower_expr(cond);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let then_bb = self.new_block();

                if else_branch.is_none() {
                    let join_bb = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond: cond_op,
                        then_bb,
                        else_bb: join_bb,
                    });

                    self.current_bb = then_bb;
                    let _ = self.lower_block(then_block, None);
                    if !self.current_block_terminated() {
                        self.terminate(Terminator::Goto(join_bb));
                    }

                    self.current_bb = join_bb;
                    return Operand::Unit;
                }

                let branch_target = target_ty
                    .cloned()
                    .or_else(|| self.sema.expr_types.get(&expr.id()).cloned());
                let res_mir_ty = branch_target
                    .as_ref()
                    .map(|t| MirTy::from_sema(t, self.ptr_width))
                    .unwrap_or(ty);

                let else_bb = self.new_block();
                let res_local = if res_mir_ty != MirTy::Void {
                    Some(self.alloc_temp(res_mir_ty.clone()))
                } else {
                    None
                };

                self.terminate(Terminator::Branch {
                    cond: cond_op,
                    then_bb,
                    else_bb,
                });

                // Then
                self.current_bb = then_bb;
                let then_val = self.lower_block(then_block, branch_target.as_ref());
                let then_fallthrough = if !self.current_block_terminated() {
                    Some((self.current_bb, then_val))
                } else {
                    None
                };

                // Else
                self.current_bb = else_bb;
                let else_val = match else_branch {
                    Some(ElseBranch::Block(b)) => self.lower_block(b, branch_target.as_ref()),
                    Some(ElseBranch::If(e)) => Some(match branch_target.as_ref() {
                        Some(t) => self.lower_expr_as(e, t),
                        None => self.lower_expr(e),
                    }),
                    None => unreachable!(),
                };
                let else_fallthrough = if !self.current_block_terminated() {
                    Some((self.current_bb, else_val))
                } else {
                    None
                };

                if then_fallthrough.is_none() && else_fallthrough.is_none() {
                    // Both branches terminated (return/break/continue); leave current block terminated.
                    return Operand::Unit;
                }

                let join_bb = self.new_block();
                for fallthrough in [then_fallthrough, else_fallthrough].into_iter().flatten() {
                    let (bb, val_opt) = fallthrough;
                    self.current_bb = bb;
                    if let (Some(dst), Some(v)) = (res_local, val_opt) {
                        let v = self.coerce_operand(v, res_mir_ty.clone());
                        self.emit(MirStmt::Assign(dst, Rvalue::Use(v)));
                    }
                    self.terminate(Terminator::Goto(join_bb));
                }

                self.current_bb = join_bb;
                res_local.map(Operand::Local).unwrap_or(Operand::Unit)
            }

            Expr::While { cond, body, .. } => {
                // Proof erasure: `invariant` and `decreases` clauses are completely dropped!
                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();

                self.terminate(Terminator::Goto(header_bb));

                self.current_bb = header_bb;
                let cond_op = self.lower_expr(cond);
                if !self.current_block_terminated() {
                    self.terminate(Terminator::Branch {
                        cond: cond_op,
                        then_bb: body_bb,
                        else_bb: exit_bb,
                    });
                }

                self.loop_stack.push(LoopTargets {
                    continue_bb: header_bb,
                    break_bb: exit_bb,
                    has_break: false,
                });
                self.current_bb = body_bb;
                let _ = self.lower_block(body, None);
                if !self.current_block_terminated() {
                    self.terminate(Terminator::Goto(header_bb));
                }
                self.loop_stack.pop();

                self.current_bb = exit_bb;
                Operand::Unit
            }

            Expr::Loop { body, .. } => {
                let body_bb = self.new_block();
                let exit_bb = self.new_block();
                self.terminate(Terminator::Goto(body_bb));

                self.loop_stack.push(LoopTargets {
                    continue_bb: body_bb,
                    break_bb: exit_bb,
                    has_break: false,
                });
                self.current_bb = body_bb;
                let _ = self.lower_block(body, None);
                if !self.current_block_terminated() {
                    self.terminate(Terminator::Goto(body_bb));
                }
                let target = self.loop_stack.pop();

                self.current_bb = exit_bb;
                if !target.is_some_and(|t| t.has_break) {
                    // No `break` targets `exit_bb`, so fallthrough after `loop` is unreachable.
                    self.terminate(Terminator::Unreachable);
                }
                Operand::Unit
            }

            Expr::Match {
                scrutinee, arms, ..
            } => {
                let scrut_op = self.lower_expr(scrutinee);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let scrut_sema_ty = self
                    .sema
                    .expr_types
                    .get(&scrutinee.id())
                    .cloned()
                    .unwrap_or(Ty::Error);
                let scrut_mir_ty = MirTy::from_sema(&scrut_sema_ty, self.ptr_width);
                let scrut_val = if scrut_mir_ty != MirTy::Void {
                    let s_loc = self.alloc_temp(scrut_mir_ty);
                    self.emit(MirStmt::Assign(s_loc, Rvalue::Use(scrut_op)));
                    Operand::Local(s_loc)
                } else {
                    Operand::Unit
                };

                let arm_target = target_ty
                    .cloned()
                    .or_else(|| self.sema.expr_types.get(&expr.id()).cloned());
                let res_mir_ty = arm_target
                    .as_ref()
                    .map(|t| MirTy::from_sema(t, self.ptr_width))
                    .unwrap_or(ty);
                let res_local = if res_mir_ty != MirTy::Void {
                    Some(self.alloc_temp(res_mir_ty.clone()))
                } else {
                    None
                };

                let mut fallthroughs: Vec<(BlockId, Option<Operand>)> = Vec::new();
                for arm in arms {
                    let body_bb = self.new_block();
                    let next_check_bb = self.new_block();

                    self.scopes.push(HashMap::new());
                    self.lower_pattern_check(
                        &arm.pat,
                        scrut_val.clone(),
                        &scrut_sema_ty,
                        next_check_bb,
                    );
                    if !self.current_block_terminated() {
                        self.terminate(Terminator::Goto(body_bb));
                    }

                    self.current_bb = body_bb;
                    let arm_val = match arm_target.as_ref() {
                        Some(t) => self.lower_expr_as(&arm.body, t),
                        None => self.lower_expr(&arm.body),
                    };
                    self.scopes.pop();
                    if !self.current_block_terminated() {
                        fallthroughs.push((self.current_bb, Some(arm_val)));
                    }

                    self.current_bb = next_check_bb;
                }

                // Exhaustive match fallback is statically unreachable.
                self.terminate(Terminator::Unreachable);

                if fallthroughs.is_empty() {
                    return Operand::Unit;
                }

                let join_bb = self.new_block();
                for (bb, val_opt) in fallthroughs {
                    self.current_bb = bb;
                    if let (Some(dst), Some(v)) = (res_local, val_opt) {
                        let v = self.coerce_operand(v, res_mir_ty.clone());
                        self.emit(MirStmt::Assign(dst, Rvalue::Use(v)));
                    }
                    self.terminate(Terminator::Goto(join_bb));
                }

                self.current_bb = join_bb;
                res_local.map(Operand::Local).unwrap_or(Operand::Unit)
            }

            Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
                self.lower_block(block, target_ty).unwrap_or(Operand::Unit)
            }

            _ => Operand::Unit,
        }
    }

    fn lower_pattern_check(&mut self, pat: &Pattern, val: Operand, sema_ty: &Ty, fail_bb: BlockId) {
        match pat {
            Pattern::Wildcard { .. } => {}

            Pattern::Ident { name, .. } => {
                let local_ty = MirTy::from_sema(sema_ty, self.ptr_width);
                let local =
                    self.alloc_local(self.interner.resolve(*name).to_string(), local_ty.clone());
                if local_ty != MirTy::Void {
                    let coerced = self.coerce_operand(val, local_ty);
                    self.emit(MirStmt::Assign(local, Rvalue::Use(coerced)));
                }
                self.bind_var(*name, local);
            }

            Pattern::BoolLit { value, .. } => {
                let pass_bb = self.new_block();
                if *value {
                    self.terminate(Terminator::Branch {
                        cond: val,
                        then_bb: pass_bb,
                        else_bb: fail_bb,
                    });
                } else {
                    self.terminate(Terminator::Branch {
                        cond: val,
                        then_bb: fail_bb,
                        else_bb: pass_bb,
                    });
                }
                self.current_bb = pass_bb;
            }

            Pattern::IntLit {
                base, neg, span, ..
            } => {
                let int_val = parse_int_pattern_i128(self.src, *span, *base, *neg);
                let int_ty = MirTy::from_sema(sema_ty, self.ptr_width);
                let coerced = self.coerce_operand(val, int_ty.clone());
                let cmp = self.alloc_temp(MirTy::Bool);
                self.emit(MirStmt::Assign(
                    cmp,
                    Rvalue::Binary {
                        op: MirBinOp::Eq,
                        lhs: coerced,
                        rhs: Operand::ConstInt {
                            value: int_val,
                            ty: int_ty.clone(),
                        },
                        ty: int_ty,
                        no_wrap: false,
                    },
                ));
                let pass_bb = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: Operand::Local(cmp),
                    then_bb: pass_bb,
                    else_bb: fail_bb,
                });
                self.current_bb = pass_bb;
            }

            Pattern::Tuple { elems, .. } => {
                if elems.is_empty() {
                    return;
                }
                let elem_tys = match sema_ty {
                    Ty::Tuple(ts) => ts.as_slice(),
                    _ => &[],
                };
                for (i, sub_pat) in elems.iter().enumerate() {
                    let elem_sema = elem_tys.get(i).cloned().unwrap_or(Ty::Error);
                    let elem_mir_ty = MirTy::from_sema(&elem_sema, self.ptr_width);
                    let sub_val = if elem_mir_ty == MirTy::Void {
                        Operand::Unit
                    } else {
                        let tmp = self.alloc_temp(elem_mir_ty);
                        self.emit(MirStmt::Assign(
                            tmp,
                            Rvalue::Field {
                                base: val.clone(),
                                idx: i as u32,
                            },
                        ));
                        Operand::Local(tmp)
                    };
                    self.lower_pattern_check(sub_pat, sub_val, &elem_sema, fail_bb);
                }
            }

            Pattern::Variant {
                segments, fields, ..
            } => {
                if segments.len() != 2 {
                    return;
                }
                let Some((eid, v_idx)) = self.sema.symbols.lookup_variant(segments[0], segments[1])
                else {
                    return;
                };
                let mir_eid = MirEnumId(eid.0);
                let u32_ty = MirTy::Int {
                    signed: false,
                    bits: 32,
                };
                let tag_tmp = self.alloc_temp(u32_ty.clone());
                self.emit(MirStmt::Assign(
                    tag_tmp,
                    Rvalue::EnumTag {
                        base: val.clone(),
                        enum_id: mir_eid,
                    },
                ));
                let cmp_tmp = self.alloc_temp(MirTy::Bool);
                self.emit(MirStmt::Assign(
                    cmp_tmp,
                    Rvalue::Binary {
                        op: MirBinOp::Eq,
                        lhs: Operand::Local(tag_tmp),
                        rhs: Operand::ConstInt {
                            value: v_idx as i128,
                            ty: u32_ty.clone(),
                        },
                        ty: u32_ty,
                        no_wrap: false,
                    },
                ));
                let pass_bb = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: Operand::Local(cmp_tmp),
                    then_bb: pass_bb,
                    else_bb: fail_bb,
                });
                self.current_bb = pass_bb;

                let field_tys = self.sema.symbols.enums[eid.0 as usize].variants[v_idx as usize]
                    .fields
                    .clone();
                for (f_idx, sub_pat) in fields.iter().enumerate() {
                    let f_sema = field_tys.get(f_idx).cloned().unwrap_or(Ty::Error);
                    let f_mir_ty = MirTy::from_sema(&f_sema, self.ptr_width);
                    let sub_val = if f_mir_ty == MirTy::Void {
                        Operand::Unit
                    } else {
                        let tmp = self.alloc_temp(f_mir_ty);
                        self.emit(MirStmt::Assign(
                            tmp,
                            Rvalue::EnumField {
                                base: val.clone(),
                                enum_id: mir_eid,
                                variant_idx: v_idx,
                                field_idx: f_idx as u32,
                            },
                        ));
                        Operand::Local(tmp)
                    };
                    self.lower_pattern_check(sub_pat, sub_val, &f_sema, fail_bb);
                }
            }
        }
    }

    fn lower_short_circuit(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Operand {
        let l = self.lower_expr(lhs);
        if self.current_block_terminated() {
            return Operand::ConstBool(false);
        }
        let dst = self.alloc_temp(MirTy::Bool);
        let rhs_bb = self.new_block();
        let short_bb = self.new_block();
        let join_bb = self.new_block();

        match op {
            BinOp::And => {
                self.terminate(Terminator::Branch {
                    cond: l,
                    then_bb: rhs_bb,
                    else_bb: short_bb,
                });
                self.current_bb = short_bb;
                self.emit(MirStmt::Assign(dst, Rvalue::Use(Operand::ConstBool(false))));
                self.terminate(Terminator::Goto(join_bb));
            }
            BinOp::Or => {
                self.terminate(Terminator::Branch {
                    cond: l,
                    then_bb: short_bb,
                    else_bb: rhs_bb,
                });
                self.current_bb = short_bb;
                self.emit(MirStmt::Assign(dst, Rvalue::Use(Operand::ConstBool(true))));
                self.terminate(Terminator::Goto(join_bb));
            }
            _ => unreachable!(),
        }

        self.current_bb = rhs_bb;
        let r = self.lower_expr(rhs);
        if !self.current_block_terminated() {
            self.emit(MirStmt::Assign(dst, Rvalue::Use(r)));
            self.terminate(Terminator::Goto(join_bb));
        }

        self.current_bb = join_bb;
        Operand::Local(dst)
    }
}

fn assign_to_binop(op: AssignOp) -> MirBinOp {
    match op {
        AssignOp::AddAssign => MirBinOp::Add,
        AssignOp::SubAssign => MirBinOp::Sub,
        AssignOp::MulAssign => MirBinOp::Mul,
        AssignOp::DivAssign => MirBinOp::Div,
        AssignOp::RemAssign => MirBinOp::Rem,
        AssignOp::BitAndAssign => MirBinOp::BitAnd,
        AssignOp::BitOrAssign => MirBinOp::BitOr,
        AssignOp::BitXorAssign => MirBinOp::BitXor,
        AssignOp::ShlAssign => MirBinOp::Shl,
        AssignOp::ShrAssign => MirBinOp::Shr,
        AssignOp::Assign => unreachable!(),
    }
}

fn parse_int_lit_i128(src: &str, span: diagnostics::Span, base: IntBase) -> i128 {
    let raw = &src[span.range()];
    let mut stripped = raw;
    for suf in [
        "usize", "isize", "u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "int", "nat",
    ] {
        if let Some(p) = raw.strip_suffix(suf) {
            stripped = p.trim_end_matches('_');
            break;
        }
    }
    let without_prefix = match base {
        IntBase::Hex => stripped
            .strip_prefix("0x")
            .or_else(|| stripped.strip_prefix("0X"))
            .unwrap_or(stripped),
        IntBase::Oct => stripped
            .strip_prefix("0o")
            .or_else(|| stripped.strip_prefix("0O"))
            .unwrap_or(stripped),
        IntBase::Bin => stripped
            .strip_prefix("0b")
            .or_else(|| stripped.strip_prefix("0B"))
            .unwrap_or(stripped),
        IntBase::Dec => stripped,
    };
    let digits: String = without_prefix.chars().filter(|&c| c != '_').collect();
    i128::from_str_radix(&digits, base as u32).unwrap_or(0)
}

fn parse_int_pattern_i128(src: &str, span: diagnostics::Span, base: IntBase, neg: bool) -> i128 {
    let raw = &src[span.range()];
    let without_neg = if neg {
        raw.trim_start()
            .strip_prefix('-')
            .unwrap_or(raw)
            .trim_start()
    } else {
        raw.trim()
    };
    let mut stripped = without_neg;
    for suf in [
        "usize", "isize", "u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "int", "nat",
    ] {
        if let Some(p) = without_neg.strip_suffix(suf) {
            stripped = p.trim_end_matches('_');
            break;
        }
    }
    let without_prefix = match base {
        IntBase::Hex => stripped
            .strip_prefix("0x")
            .or_else(|| stripped.strip_prefix("0X"))
            .unwrap_or(stripped),
        IntBase::Oct => stripped
            .strip_prefix("0o")
            .or_else(|| stripped.strip_prefix("0O"))
            .unwrap_or(stripped),
        IntBase::Bin => stripped
            .strip_prefix("0b")
            .or_else(|| stripped.strip_prefix("0B"))
            .unwrap_or(stripped),
        IntBase::Dec => stripped,
    };
    let digits: String = without_prefix.chars().filter(|&c| c != '_').collect();
    let mag = i128::from_str_radix(&digits, base as u32).unwrap_or(0);
    if neg { -mag } else { mag }
}
