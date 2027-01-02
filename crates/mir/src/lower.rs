//! Proof Erasure (`erase`) and AST -> Bare-Metal MIR lowering.
//!
//! Strips all `spec fn`, `theorem`, `axiom`, `ghost` params/bindings,
//! contracts, `assert`/`assume`, and `proof { ... }` blocks.

use std::collections::HashMap;

use lexer::{IntBase, Interner, Symbol};
use parser::{
    AssignOp, BinOp, Block, ElseBranch, Expr, FnDecl, FnKind, Item, Program, Stmt, UnaryOp,
};
use sema::{PtrWidth, SemaResult, Ty};

use crate::mir::{
    BasicBlock, BlockId, LocalId, MirBinOp, MirFn, MirLocalDecl, MirProgram, MirStmt, MirTy,
    MirUnaryOp, Operand, Rvalue, Terminator,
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
    let mut functions = Vec::new();
    for item in &program.items {
        // Erase `spec fn`, `theorem`, `axiom`, `struct`, `type`, `const` metadata.
        if let Item::Fn(f) = item
            && f.kind != FnKind::Spec
        {
            functions.push(lower_fn(f, sema, src, interner, ptr_width));
        }
    }
    MirProgram {
        ptr_width,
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

    let ret_ty = sig
        .map(|s| MirTy::from_sema(&s.ret, ptr_width))
        .unwrap_or(MirTy::Void);

    let mut builder = FnBuilder {
        sema,
        src,
        interner,
        ptr_width,
        ret_ty,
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
            let id = builder.alloc_local(pname, mty);
            builder.bind_var(p.name, id);
            params.push((id, mty));
        }
    }

    let tail_op = builder.lower_block(&f.body);
    if !builder.current_block_terminated() {
        if ret_ty == MirTy::Void {
            builder.terminate(Terminator::Return(None));
        } else if let Some(op) = tail_op {
            let op = builder.coerce_operand(op, ret_ty);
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

    fn operand_ty(&self, op: Operand) -> MirTy {
        match op {
            Operand::Local(id) => self.locals[id.0 as usize].ty,
            Operand::ConstInt { ty, .. } => ty,
            Operand::ConstBool(_) => MirTy::Bool,
            Operand::Unit => MirTy::Void,
        }
    }

    fn coerce_operand(&mut self, op: Operand, to: MirTy) -> Operand {
        let from = self.operand_ty(op);
        if from == to || to == MirTy::Void {
            return op;
        }
        match op {
            Operand::ConstInt { value, .. } if matches!(to, MirTy::Int { .. }) => {
                Operand::ConstInt { value, ty: to }
            }
            _ => {
                let dst = self.alloc_temp(to);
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

    fn lower_block(&mut self, block: &Block) -> Option<Operand> {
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
            block.tail.as_deref().map(|e| self.lower_expr(e))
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
                let val_op = self.lower_expr(value);
                if self.current_block_terminated() {
                    return true;
                }
                let ty = self
                    .sema
                    .locals
                    .iter()
                    .find(|l| l.name == *name && l.span == *span)
                    .map(|l| MirTy::from_sema(&l.ty, self.ptr_width))
                    .unwrap_or_else(|| self.expr_mir_ty(value));
                let val_op = self.coerce_operand(val_op, ty);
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
                let op = value.as_ref().map(|e| self.lower_expr(e));
                if self.current_block_terminated() {
                    return true;
                }
                let ret_op = if self.ret_ty == MirTy::Void {
                    None
                } else {
                    op.map(|o| self.coerce_operand(o, self.ret_ty))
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

    fn lower_expr(&mut self, expr: &Expr) -> Operand {
        let ty = self.expr_mir_ty(expr);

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

            Expr::Path { segments, .. } if segments.len() == 1 => {
                if let Some(id) = self.lookup_var(segments[0]) {
                    Operand::Local(id)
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
                    let v = self.coerce_operand(v, ty);
                    let dst = self.alloc_temp(ty);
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
                    let v = self.coerce_operand(v, ty);
                    let dst = self.alloc_temp(ty);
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
                    let dst = self.alloc_temp(ty);
                    self.emit(MirStmt::Assign(dst, Rvalue::LoadPtr { ptr, ty }));
                    Operand::Local(dst)
                }
                UnaryOp::Ref | UnaryOp::RefMut => {
                    if let Expr::Path { segments, .. } = operand.as_ref()
                        && segments.len() == 1
                        && let Some(id) = self.lookup_var(segments[0])
                    {
                        let dst = self.alloc_temp(MirTy::Ptr);
                        self.emit(MirStmt::Assign(dst, Rvalue::AddrOf(id)));
                        return Operand::Local(dst);
                    }
                    if let Expr::Unary {
                        op: UnaryOp::Deref,
                        operand: inner,
                        ..
                    } = operand.as_ref()
                    {
                        return self.lower_expr(inner);
                    }
                    self.lower_expr(operand)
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
                let l = self.coerce_operand(l, op_ty);
                let r = self.coerce_operand(r, op_ty);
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
                    op_ty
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
                let dst = self.alloc_temp(ty);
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
                let val_op = self.lower_expr(value);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let target_ty = self.expr_mir_ty(target);
                let val_op = self.coerce_operand(val_op, target_ty);
                match target.as_ref() {
                    Expr::Path { segments, .. } if segments.len() == 1 => {
                        if let Some(local) = self.lookup_var(segments[0]) {
                            let local_ty = self.locals[local.0 as usize].ty;
                            let val_op = self.coerce_operand(val_op, local_ty);
                            if *op == AssignOp::Assign {
                                self.emit(MirStmt::Assign(local, Rvalue::Use(val_op)));
                            } else {
                                let mop = assign_to_binop(*op);
                                let no_wrap =
                                    matches!(mop, MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul);
                                let tmp = self.alloc_temp(local_ty);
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
                    Expr::Unary {
                        op: UnaryOp::Deref,
                        operand,
                        ..
                    } => {
                        let ptr = self.lower_expr(operand);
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
                            let old_tmp = self.alloc_temp(target_ty);
                            self.emit(MirStmt::Assign(
                                old_tmp,
                                Rvalue::LoadPtr { ptr, ty: target_ty },
                            ));
                            let new_tmp = self.alloc_temp(target_ty);
                            self.emit(MirStmt::Assign(
                                new_tmp,
                                Rvalue::Binary {
                                    op: mop,
                                    lhs: Operand::Local(old_tmp),
                                    rhs: val_op,
                                    ty: target_ty,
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
                    _ => {}
                }
                Operand::Unit
            }

            Expr::Call { callee, args, .. } => {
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
                        let arg_op = self.lower_expr(a);
                        if self.current_block_terminated() {
                            return Operand::Unit;
                        }
                        let arg_op = if let Some(p) = param {
                            let param_ty = MirTy::from_sema(&p.ty, self.ptr_width);
                            self.coerce_operand(arg_op, param_ty)
                        } else {
                            arg_op
                        };
                        lowered_args.push(arg_op);
                    }
                }
                let dst = self.alloc_temp(ty);
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::Call {
                        callee: callee_name,
                        args: lowered_args,
                        ret_ty: ty,
                    },
                ));
                if ty == MirTy::Void {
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
                    let recv = self.coerce_operand(recv, ty);
                    let rhs = self.coerce_operand(rhs, ty);
                    let mop = match m {
                        "wrapping_add" => MirBinOp::Add,
                        "wrapping_sub" => MirBinOp::Sub,
                        "wrapping_mul" => MirBinOp::Mul,
                        _ => unreachable!(),
                    };
                    let dst = self.alloc_temp(ty);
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
                    let _ = self.lower_block(then_block);
                    if !self.current_block_terminated() {
                        self.terminate(Terminator::Goto(join_bb));
                    }

                    self.current_bb = join_bb;
                    return Operand::Unit;
                }

                let else_bb = self.new_block();
                let res_local = if ty != MirTy::Void {
                    Some(self.alloc_temp(ty))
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
                let then_val = self.lower_block(then_block);
                let then_fallthrough = if !self.current_block_terminated() {
                    Some((self.current_bb, then_val))
                } else {
                    None
                };

                // Else
                self.current_bb = else_bb;
                let else_val = match else_branch {
                    Some(ElseBranch::Block(b)) => self.lower_block(b),
                    Some(ElseBranch::If(e)) => Some(self.lower_expr(e)),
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
                        let v = self.coerce_operand(v, ty);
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
                let _ = self.lower_block(body);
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
                let _ = self.lower_block(body);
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

            Expr::Block { block, .. } | Expr::UnsafeBlock { block, .. } => {
                self.lower_block(block).unwrap_or(Operand::Unit)
            }

            _ => Operand::Unit,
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
