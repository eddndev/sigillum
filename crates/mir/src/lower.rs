//! Proof Erasure (`erase`), Demand-Driven Monomorphization, and AST -> Bare-Metal MIR lowering.
//!
//! Strips all `spec fn`, `theorem`, `axiom`, `ghost` params/bindings,
//! contracts, `assert`/`assume`, and `proof { ... }` blocks, and instantiates
//! only the reachable monomorphic specializations of generic structs, enums,
//! and runtime functions.

use std::collections::{HashMap, HashSet, VecDeque};

use diagnostics::SourceProvider;
use lexer::{IntBase, Interner, Symbol, decode_byte_string_lit, decode_string_lit};
use parser::{
    AssignOp, BinOp, Block, ConstDecl, ElseBranch, Expr, FnDecl, FnKind, Pattern, Program, Stmt,
    UnaryOp,
};
use sema::{
    ConstVal, DefId, EnumId, ExternFnId, FnId, GenericParamKind, IntWidth, PtrWidth,
    ResolvedTraitImpl, SemaResult, Signedness, StructId, SymbolTable, TraitId, TraitImplId, Ty,
};

use crate::mir::{
    BasicBlock, BlockId, LocalId, MirBinOp, MirEnumDef, MirEnumId, MirExternFn, MirFn,
    MirLocalDecl, MirParamAttr, MirProgram, MirStmt, MirStructDef, MirStructId, MirTy, MirUnaryOp,
    MirVariantDef, Operand, Rvalue, Terminator,
};

/// Hard safety cap on total monomorphized struct + enum + function instances.
pub const MAX_MONO_INSTANCES: usize = 4096;

/// Collision-free Polish prefix name mangler for monomorphized items.
///
/// Examples:
/// - `Option<u64>` -> `Option__u64`
/// - `Result<usize, u32>` -> `Result__usize__u32`
/// - `Pair<u64, u32>` -> `Pair__u64__u32`
/// - `Option<Pair<u64, u32>>` -> `Option__Pair__u64__u32`
/// - `RingBuffer<u64, 4>` -> `RingBuffer__u64__4`
/// - `RingBuffer::new<u64, 4>` -> `RingBuffer__new__u64__4`
/// - `Option<()>` -> `Option__unit`
/// - `Option<[u64; 4]>` -> `Option__arr4__u64`
/// - `Option<(u64, bool)>` -> `Option__tup2__u64__bool`
/// - `Option<&[u64]>` -> `Option__ref__slice__u64`
/// - `unwrap_or<u64>` -> `unwrap_or__u64`
pub fn mangle_mono_name(
    base: &str,
    type_args: &[Ty],
    const_args: &[ConstVal],
    param_order: &[GenericParamKind],
    symbols: &SymbolTable,
    interner: &Interner,
) -> String {
    if type_args.is_empty() && const_args.is_empty() {
        return base.to_string();
    }
    let mut parts = vec![base.to_string()];
    mangle_generic_args(
        type_args,
        const_args,
        param_order,
        symbols,
        interner,
        &mut parts,
    );
    parts.join("__")
}

fn mangle_generic_args(
    type_args: &[Ty],
    const_args: &[ConstVal],
    param_order: &[GenericParamKind],
    symbols: &SymbolTable,
    interner: &Interner,
    out: &mut Vec<String>,
) {
    if !param_order.is_empty() {
        for &kind in param_order {
            match kind {
                GenericParamKind::Type(i) => {
                    if let Some(arg) = type_args.get(i as usize) {
                        mangle_ty_parts(arg, symbols, interner, out);
                    }
                }
                GenericParamKind::Const(j) => {
                    if let Some(&cv) = const_args.get(j as usize) {
                        mangle_const_part(cv, interner, out);
                    }
                }
            }
        }
    } else {
        for arg in type_args {
            mangle_ty_parts(arg, symbols, interner, out);
        }
        for &cv in const_args {
            mangle_const_part(cv, interner, out);
        }
    }
}

fn mangle_const_part(cv: ConstVal, interner: &Interner, out: &mut Vec<String>) {
    match cv {
        ConstVal::Value(n) => out.push(n.to_string()),
        ConstVal::Param { name, .. } => out.push(interner.resolve(name).to_string()),
        ConstVal::Error => out.push("err".into()),
    }
}

fn mangle_ty_parts(ty: &Ty, symbols: &SymbolTable, interner: &Interner, out: &mut Vec<String>) {
    match ty {
        Ty::Unit => out.push("unit".into()),
        Ty::Never => out.push("never".into()),
        Ty::Bool => out.push("bool".into()),
        Ty::Char => out.push("char".into()),
        Ty::Str => out.push("str".into()),
        Ty::Int(Signedness::Unsigned, IntWidth::B8) => out.push("u8".into()),
        Ty::Int(Signedness::Unsigned, IntWidth::B16) => out.push("u16".into()),
        Ty::Int(Signedness::Unsigned, IntWidth::B32) => out.push("u32".into()),
        Ty::Int(Signedness::Unsigned, IntWidth::B64) => out.push("u64".into()),
        Ty::Int(Signedness::Unsigned, IntWidth::Ptr) => out.push("usize".into()),
        Ty::Int(Signedness::Signed, IntWidth::B8) => out.push("i8".into()),
        Ty::Int(Signedness::Signed, IntWidth::B16) => out.push("i16".into()),
        Ty::Int(Signedness::Signed, IntWidth::B32) => out.push("i32".into()),
        Ty::Int(Signedness::Signed, IntWidth::B64) => out.push("i64".into()),
        Ty::Int(Signedness::Signed, IntWidth::Ptr) => out.push("isize".into()),
        Ty::IntVar => out.push("i64".into()),
        Ty::MathInt => out.push("int".into()),
        Ty::MathNat => out.push("nat".into()),
        Ty::Prop => out.push("prop".into()),
        Ty::Seq(elem) => {
            out.push("seq".into());
            mangle_ty_parts(elem, symbols, interner, out);
        }
        Ty::Array(elem, len) => {
            out.push(format!("arr{}", len.as_u64().unwrap_or(0)));
            mangle_ty_parts(elem, symbols, interner, out);
        }
        Ty::Slice(elem) => {
            out.push("slice".into());
            mangle_ty_parts(elem, symbols, interner, out);
        }
        Ty::Tuple(elems) => {
            out.push(format!("tup{}", elems.len()));
            for e in elems {
                mangle_ty_parts(e, symbols, interner, out);
            }
        }
        Ty::Ref { is_mut, inner } => {
            out.push(if *is_mut { "refmut" } else { "ref" }.into());
            mangle_ty_parts(inner, symbols, interner, out);
        }
        Ty::RawPtr { is_mut, inner } => {
            out.push(if *is_mut { "ptrmut" } else { "ptrconst" }.into());
            mangle_ty_parts(inner, symbols, interner, out);
        }
        Ty::Struct(sid, args, cargs) => {
            out.push(symbols.struct_mir_stem(*sid, interner));
            let param_order = symbols
                .structs
                .get(sid.0 as usize)
                .map(|s| s.param_order.as_slice())
                .unwrap_or(&[]);
            mangle_generic_args(args, cargs, param_order, symbols, interner, out);
        }
        Ty::StructView(sid, args, cargs) => {
            out.push(format!("{}_view", symbols.struct_mir_stem(*sid, interner)));
            let param_order = symbols
                .structs
                .get(sid.0 as usize)
                .map(|s| s.param_order.as_slice())
                .unwrap_or(&[]);
            mangle_generic_args(args, cargs, param_order, symbols, interner, out);
        }
        Ty::Enum(eid, args, cargs) => {
            out.push(symbols.enum_mir_stem(*eid, interner));
            let param_order = symbols
                .enums
                .get(eid.0 as usize)
                .map(|e| e.param_order.as_slice())
                .unwrap_or(&[]);
            mangle_generic_args(args, cargs, param_order, symbols, interner, out);
        }
        Ty::EnumView(eid, args, cargs) => {
            out.push(format!("{}_view", symbols.enum_mir_stem(*eid, interner)));
            let param_order = symbols
                .enums
                .get(eid.0 as usize)
                .map(|e| e.param_order.as_slice())
                .unwrap_or(&[]);
            mangle_generic_args(args, cargs, param_order, symbols, interner, out);
        }
        Ty::Param { name, .. } => {
            out.push(interner.resolve(*name).to_string());
        }
        Ty::Error => out.push("err".into()),
    }
}

/// Erase all verification artifacts, monomorphize reachable generic instances,
/// and lower executable `fn` / `sealed fn` items into a bare-metal [`MirProgram`].
pub fn erase_and_lower<S: SourceProvider + ?Sized>(
    program: &Program,
    sema: &SemaResult,
    sources: &S,
    interner: &Interner,
    ptr_width: PtrWidth,
) -> MirProgram {
    let provider: &dyn SourceProvider = &sources;
    let fn_decls = program.collect_fn_decls();
    let const_decls = program.collect_const_decls();

    let mut ctx = MonoCtx {
        sema,
        sources: provider,
        interner,
        ptr_width,
        fn_decls,
        const_decls,
        struct_cache: HashMap::new(),
        enum_cache: HashMap::new(),
        fn_cache: HashMap::new(),
        extern_fn_names: HashSet::new(),
        byte_literal_cache: HashMap::new(),
        used_struct_names: HashSet::new(),
        used_enum_names: HashSet::new(),
        used_fn_names: HashSet::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        extern_fns: Vec::new(),
        byte_literals: Vec::new(),
        functions: Vec::new(),
        fn_worklist: VecDeque::new(),
        total_instances: 0,
    };

    // 1. Seed non-generic structs and enums.
    let non_generic_structs: Vec<StructId> = sema
        .symbols
        .structs
        .iter()
        .filter(|s| s.type_params.is_empty() && s.const_params.is_empty())
        .map(|s| s.id)
        .collect();
    for sid in non_generic_structs {
        ctx.ensure_struct(sid, &[], &[]);
    }

    let non_generic_enums: Vec<EnumId> = sema
        .symbols
        .enums
        .iter()
        .filter(|e| e.type_params.is_empty() && e.const_params.is_empty())
        .map(|e| e.id)
        .collect();
    for eid in non_generic_enums {
        ctx.ensure_enum(eid, &[], &[]);
    }

    // 2. Seed non-generic runtime functions (note: `<'a>` lifetime functions have
    // empty `type_params` and `const_params` and ARE roots!).
    // Skip trait impl methods here so only reachable trait impls are monomorphized on demand.
    let root_fns: Vec<FnId> = sema
        .symbols
        .fns
        .iter()
        .filter(|sig| {
            sig.kind != FnKind::Spec
                && sig.type_params.is_empty()
                && sig.const_params.is_empty()
                && !sema.symbols.impl_method_info.contains_key(&sig.id)
        })
        .map(|sig| sig.id)
        .collect();
    for fid in root_fns {
        ctx.ensure_fn(fid, &[], &[]);
    }

    // 3. Drain demand-driven monomorphization worklist until fixpoint.
    while let Some((fid, type_args, const_args, mono_name)) = ctx.fn_worklist.pop_front() {
        let mir_fn = ctx.lower_fn_instance(fid, &type_args, &const_args, mono_name);
        ctx.functions.push(mir_fn);
    }

    MirProgram {
        ptr_width,
        structs: ctx.structs,
        enums: ctx.enums,
        extern_fns: ctx.extern_fns,
        byte_literals: ctx.byte_literals,
        functions: ctx.functions,
    }
}

struct MonoCtx<'a> {
    sema: &'a SemaResult,
    sources: &'a dyn SourceProvider,
    interner: &'a Interner,
    ptr_width: PtrWidth,
    fn_decls: Vec<&'a FnDecl>,
    const_decls: Vec<&'a ConstDecl>,
    struct_cache: HashMap<(StructId, Vec<Ty>, Vec<ConstVal>), MirStructId>,
    enum_cache: HashMap<(EnumId, Vec<Ty>, Vec<ConstVal>), MirEnumId>,
    fn_cache: HashMap<(FnId, Vec<Ty>, Vec<ConstVal>), String>,
    extern_fn_names: HashSet<String>,
    byte_literal_cache: HashMap<Vec<u8>, u32>,
    used_struct_names: HashSet<String>,
    used_enum_names: HashSet<String>,
    used_fn_names: HashSet<String>,
    structs: Vec<MirStructDef>,
    enums: Vec<MirEnumDef>,
    extern_fns: Vec<MirExternFn>,
    byte_literals: Vec<Vec<u8>>,
    functions: Vec<MirFn>,
    fn_worklist: VecDeque<(FnId, Vec<Ty>, Vec<ConstVal>, String)>,
    total_instances: usize,
}

fn alloc_unique_name(used: &mut HashSet<String>, candidate: String) -> String {
    if used.insert(candidate.clone()) {
        return candidate;
    }
    let mut suffix = 1usize;
    loop {
        let disambiguated = format!("{candidate}_m{suffix}");
        if used.insert(disambiguated.clone()) {
            return disambiguated;
        }
        suffix += 1;
    }
}

impl<'a> MonoCtx<'a> {
    fn bump_instance_count(&mut self) {
        self.total_instances += 1;
        assert!(
            self.total_instances <= MAX_MONO_INSTANCES,
            "monomorphization instance limit ({MAX_MONO_INSTANCES}) exceeded"
        );
    }

    fn ensure_struct(
        &mut self,
        sid: StructId,
        type_args: &[Ty],
        const_args: &[ConstVal],
    ) -> MirStructId {
        let key = (sid, type_args.to_vec(), const_args.to_vec());
        if let Some(&cached) = self.struct_cache.get(&key) {
            return cached;
        }
        self.bump_instance_count();

        let mir_id = MirStructId(self.structs.len() as u32);
        let base_name = self.sema.symbols.struct_mir_stem(sid, self.interner);
        let param_order = &self.sema.symbols.structs[sid.0 as usize].param_order;
        let candidate = mangle_mono_name(
            &base_name,
            type_args,
            const_args,
            param_order,
            &self.sema.symbols,
            self.interner,
        );
        let name = alloc_unique_name(&mut self.used_struct_names, candidate);

        // Pre-insert before recursing on fields so recursive pointer-mediated ADTs terminate.
        self.struct_cache.insert(key, mir_id);
        self.structs.push(MirStructDef {
            id: mir_id,
            name,
            fields: Vec::new(),
        });

        let raw_fields: Vec<(String, Ty)> = self.sema.symbols.structs[sid.0 as usize]
            .fields
            .iter()
            .map(|f| {
                (
                    self.interner.resolve(f.name).to_string(),
                    f.ty.subst(type_args, const_args),
                )
            })
            .collect();

        let lowered_fields: Vec<(String, MirTy)> = raw_fields
            .into_iter()
            .map(|(fname, fty)| (fname, self.lower_ty(&fty)))
            .collect();
        self.structs[mir_id.0 as usize].fields = lowered_fields;

        mir_id
    }

    fn ensure_enum(&mut self, eid: EnumId, type_args: &[Ty], const_args: &[ConstVal]) -> MirEnumId {
        let key = (eid, type_args.to_vec(), const_args.to_vec());
        if let Some(&cached) = self.enum_cache.get(&key) {
            return cached;
        }
        self.bump_instance_count();

        let mir_id = MirEnumId(self.enums.len() as u32);
        let base_name = self.sema.symbols.enum_mir_stem(eid, self.interner);
        let param_order = &self.sema.symbols.enums[eid.0 as usize].param_order;
        let candidate = mangle_mono_name(
            &base_name,
            type_args,
            const_args,
            param_order,
            &self.sema.symbols,
            self.interner,
        );
        let name = alloc_unique_name(&mut self.used_enum_names, candidate);
        let layout = self
            .sema
            .symbols
            .enum_layout(eid, type_args, const_args, self.ptr_width);

        // Pre-insert before recursing on variant payloads.
        self.enum_cache.insert(key, mir_id);
        self.enums.push(MirEnumDef {
            id: mir_id,
            name,
            size: layout.as_ref().map(|l| l.size).unwrap_or(4),
            align: layout.as_ref().map(|l| l.align).unwrap_or(4),
            payload_size: layout.as_ref().map(|l| l.payload_size).unwrap_or(0),
            variants: Vec::new(),
        });

        let raw_variants: Vec<(String, Vec<Ty>)> = self.sema.symbols.enums[eid.0 as usize]
            .variants
            .iter()
            .map(|v| {
                (
                    self.interner.resolve(v.name).to_string(),
                    v.fields
                        .iter()
                        .map(|t| t.subst(type_args, const_args))
                        .collect(),
                )
            })
            .collect();

        let lowered_variants: Vec<MirVariantDef> = raw_variants
            .into_iter()
            .map(|(vname, ftys)| MirVariantDef {
                name: vname,
                fields: ftys.iter().map(|t| self.lower_ty(t)).collect(),
            })
            .collect();
        self.enums[mir_id.0 as usize].variants = lowered_variants;

        mir_id
    }

    fn trait_impl_fn_candidate(
        &self,
        fid: FnId,
        impl_id: TraitImplId,
        type_args: &[Ty],
        const_args: &[ConstVal],
    ) -> String {
        let f = &self.sema.symbols.fns[fid.0 as usize];
        let imp = &self.sema.symbols.trait_impls[impl_id.0 as usize];
        let trait_def = &self.sema.symbols.traits[imp.trait_id.0 as usize];

        let mut mod_prefix = String::new();
        if let Some(m) = self.sema.symbols.modules.get(imp.module.0 as usize) {
            for &seg in &m.path {
                mod_prefix.push_str(self.interner.resolve(seg));
                mod_prefix.push_str("__");
            }
        }
        let trait_name = self.interner.resolve(trait_def.name);
        let concrete_target = imp.target_ty.subst(type_args, const_args);
        let mut target_parts = Vec::new();
        mangle_ty_parts(
            &concrete_target,
            &self.sema.symbols,
            self.interner,
            &mut target_parts,
        );
        let target_stem = target_parts.join("__");
        let method_name = self.interner.resolve(f.name);
        let stem = format!(
            "{mod_prefix}impl{}__{trait_name}__{target_stem}__{method_name}",
            impl_id.0
        );
        let extra_targs = type_args.get(imp.type_params.len()..).unwrap_or(&[]);
        let extra_cargs = const_args.get(imp.const_params.len()..).unwrap_or(&[]);
        mangle_mono_name(
            &stem,
            extra_targs,
            extra_cargs,
            &[],
            &self.sema.symbols,
            self.interner,
        )
    }

    fn ensure_fn(&mut self, fid: FnId, type_args: &[Ty], const_args: &[ConstVal]) -> String {
        let key = (fid, type_args.to_vec(), const_args.to_vec());
        if let Some(cached) = self.fn_cache.get(&key) {
            return cached.clone();
        }
        self.bump_instance_count();

        let candidate =
            if let Some(&(impl_id, _midx)) = self.sema.symbols.impl_method_info.get(&fid) {
                self.trait_impl_fn_candidate(fid, impl_id, type_args, const_args)
            } else {
                let base_name = self.sema.symbols.fn_mir_stem(fid, self.interner);
                let param_order = &self.sema.symbols.fns[fid.0 as usize].param_order;
                mangle_mono_name(
                    &base_name,
                    type_args,
                    const_args,
                    param_order,
                    &self.sema.symbols,
                    self.interner,
                )
            };
        let name = alloc_unique_name(&mut self.used_fn_names, candidate);

        // Pre-insert BEFORE pushing to worklist so self/mutual generic recursion terminates!
        self.fn_cache.insert(key, name.clone());
        self.fn_worklist
            .push_back((fid, type_args.to_vec(), const_args.to_vec(), name.clone()));
        name
    }

    fn ensure_extern_fn(&mut self, efid: ExternFnId) -> String {
        let sig = self.sema.symbols.extern_fns[efid.0 as usize].clone();
        let name = self.interner.resolve(sig.name).to_string();
        if self.extern_fn_names.insert(name.clone()) {
            let params: Vec<MirTy> = sig
                .params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| self.lower_ty(&p.ty))
                .collect();
            let ret_ty = self.lower_ty(&sig.ret);
            self.extern_fns.push(MirExternFn {
                name: name.clone(),
                abi: sig.abi,
                params,
                ret_ty,
            });
        }
        name
    }

    fn intern_byte_literal(&mut self, bytes: Vec<u8>) -> u32 {
        if let Some(&id) = self.byte_literal_cache.get(&bytes) {
            return id;
        }
        let id = self.byte_literals.len() as u32;
        self.byte_literal_cache.insert(bytes.clone(), id);
        self.byte_literals.push(bytes);
        id
    }

    /// Lower a concrete (substituted) semantic [`Ty`] to [`MirTy`], triggering
    /// demand-driven ADT monomorphization for by-value `Struct`/`Enum` occurrences.
    ///
    /// Does NOT eagerly recurse under `Ty::Ref` / `Ty::RawPtr` (returns `Slice` / `Ptr`).
    fn lower_ty(&mut self, ty: &Ty) -> MirTy {
        match ty {
            Ty::Unit | Ty::Never => MirTy::Void,
            Ty::Bool => MirTy::Bool,
            Ty::Char => MirTy::Int {
                signed: false,
                bits: 32,
            },
            Ty::Int(sign, width) => MirTy::Int {
                signed: *sign == Signedness::Signed,
                bits: (width.bytes(self.ptr_width) * 8) as u16,
            },
            Ty::IntVar => MirTy::Int {
                signed: true,
                bits: 64,
            },
            Ty::Ref { inner, .. } => {
                if matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) {
                    MirTy::Slice
                } else {
                    MirTy::Ptr
                }
            }
            Ty::RawPtr { .. } => MirTy::Ptr,
            Ty::Array(elem, len) => {
                MirTy::Array(Box::new(self.lower_ty(elem)), len.as_u64().unwrap_or(0))
            }
            Ty::Tuple(elems) => MirTy::Tuple(elems.iter().map(|e| self.lower_ty(e)).collect()),
            Ty::Struct(id, args, cargs) => MirTy::Struct(self.ensure_struct(*id, args, cargs)),
            Ty::Enum(id, args, cargs) => MirTy::Enum(self.ensure_enum(*id, args, cargs)),
            _ => MirTy::Int {
                signed: false,
                bits: self.ptr_width.bits() as u16,
            },
        }
    }

    fn lower_fn_instance(
        &mut self,
        fid: FnId,
        type_args: &[Ty],
        const_args: &[ConstVal],
        mono_name: String,
    ) -> MirFn {
        let f = self.fn_decls[fid.0 as usize];
        let sig = self.sema.symbols.fns[fid.0 as usize].clone();

        let ret_sema_ty = sig.ret.subst(type_args, const_args);
        let ret_ty = self.lower_ty(&ret_sema_ty);

        let mut builder = FnBuilder {
            ctx: self,
            type_subst: type_args,
            const_subst: const_args,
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
        let mut param_attrs = Vec::new();
        for p in &sig.params {
            // Erase `ghost` parameters completely!
            if p.is_ghost {
                continue;
            }
            let p_sema = p.ty.subst(type_args, const_args);
            let mty = builder.lower_ty(&p_sema);
            let attr = match &p_sema {
                Ty::Ref { is_mut, inner }
                    if mty == MirTy::Ptr && !matches!(inner.as_ref(), Ty::Slice(_) | Ty::Str) =>
                {
                    let deref_bytes = builder
                        .ctx
                        .sema
                        .symbols
                        .size_align(inner, builder.ptr_width())
                        .map(|(size, _)| size)
                        .unwrap_or(0);
                    if *is_mut {
                        MirParamAttr::MutRef { deref_bytes }
                    } else {
                        MirParamAttr::SharedRef { deref_bytes }
                    }
                }
                _ => MirParamAttr::None,
            };
            let pname = builder.ctx.interner.resolve(p.name).to_string();
            let id = builder.alloc_local(pname, mty.clone());
            builder.bind_var(p.name, id);
            params.push((id, mty));
            param_attrs.push(attr);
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
            name: mono_name,
            params,
            param_attrs,
            ret_ty,
            locals: builder.locals,
            blocks: builder.blocks,
        }
    }
}

struct LoopTargets {
    continue_bb: BlockId,
    break_bb: BlockId,
    has_break: bool,
}

struct MonoTraitTarget {
    impl_fn_id: FnId,
    callee_sym: String,
    type_args: Vec<Ty>,
    const_args: Vec<ConstVal>,
}

struct FnBuilder<'a, 'b> {
    ctx: &'b mut MonoCtx<'a>,
    type_subst: &'b [Ty],
    const_subst: &'b [ConstVal],
    ret_sema_ty: Ty,
    ret_ty: MirTy,
    locals: Vec<MirLocalDecl>,
    blocks: Vec<BasicBlock>,
    terminated: Vec<bool>,
    current_bb: BlockId,
    scopes: Vec<HashMap<Symbol, LocalId>>,
    loop_stack: Vec<LoopTargets>,
}

impl<'a, 'b> FnBuilder<'a, 'b> {
    fn ptr_width(&self) -> PtrWidth {
        self.ctx.ptr_width
    }

    fn lower_ty(&mut self, ty: &Ty) -> MirTy {
        self.ctx.lower_ty(ty)
    }

    fn expr_sema_ty(&self, expr: &Expr) -> Option<Ty> {
        self.ctx
            .sema
            .expr_types
            .get(&expr.id())
            .map(|t| t.subst(self.type_subst, self.const_subst))
    }

    fn subst_expr_type_args(&self, id: parser::ExprId) -> Vec<Ty> {
        self.ctx
            .sema
            .expr_type_args
            .get(&id)
            .map(|args| {
                args.iter()
                    .map(|t| t.subst(self.type_subst, self.const_subst))
                    .collect()
            })
            .unwrap_or_default()
    }

    fn subst_expr_const_args(&self, id: parser::ExprId) -> Vec<ConstVal> {
        self.ctx
            .sema
            .expr_const_args
            .get(&id)
            .map(|args| args.iter().map(|c| c.subst(self.const_subst)).collect())
            .unwrap_or_default()
    }

    fn subst_fn_params(
        &self,
        fid: FnId,
        type_args: &[Ty],
        const_args: &[ConstVal],
    ) -> Vec<(bool, Ty)> {
        self.ctx.sema.symbols.fns[fid.0 as usize]
            .params
            .iter()
            .map(|p| (p.is_ghost, p.ty.subst(type_args, const_args)))
            .collect()
    }

    /// Resolve a trait method dispatch (`DefId::TraitMethod(tid, midx)`) at a concrete
    /// monomorphized `Self` type into its concrete impl `FnId`, monomorphized MIR symbol,
    /// and impl generic arguments (zero vtables, static dispatch).
    fn resolve_mono_trait_method(
        &mut self,
        tid: TraitId,
        midx: u32,
        raw_self_ty: &Ty,
    ) -> Option<MonoTraitTarget> {
        let concrete_self_ty = raw_self_ty.subst(self.type_subst, self.const_subst);
        let ResolvedTraitImpl::Concrete {
            impl_id,
            type_args,
            const_args,
        } = self
            .ctx
            .sema
            .symbols
            .resolve_trait_impl_in_bounds(&concrete_self_ty, tid, &[])?
        else {
            return None;
        };
        let impl_fn_id = self
            .ctx
            .sema
            .symbols
            .trait_impls
            .get(impl_id.0 as usize)?
            .methods
            .get(midx as usize)
            .copied()
            .flatten()?;
        let callee_sym = self.ctx.ensure_fn(impl_fn_id, &type_args, &const_args);
        Some(MonoTraitTarget {
            impl_fn_id,
            callee_sym,
            type_args,
            const_args,
        })
    }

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
            Operand::GlobalBytes(_) => MirTy::Ptr,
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

    fn expr_mir_ty(&mut self, expr: &Expr) -> MirTy {
        match self.expr_sema_ty(expr) {
            Some(ty) => self.lower_ty(&ty),
            None => MirTy::Int {
                signed: false,
                bits: 64,
            },
        }
    }

    fn is_memory_place(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Unary {
                op: UnaryOp::Deref, ..
            }
            | Expr::Index { .. } => true,
            Expr::FieldAccess { target, .. } | Expr::TupleIndex { target, .. } => {
                matches!(self.expr_sema_ty(target), Some(Ty::Ref { .. }))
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
                    .ctx
                    .sema
                    .locals
                    .iter()
                    .find(|l| l.name == *name && l.span == *span)
                    .map(|l| l.ty.subst(self.type_subst, self.const_subst));
                let val_op = match &local_sema_ty {
                    Some(t) => self.lower_expr_as(value, t),
                    None => self.lower_expr(value),
                };
                if self.current_block_terminated() {
                    return true;
                }
                let ty = match &local_sema_ty {
                    Some(t) => self.lower_ty(t),
                    None => self.expr_mir_ty(value),
                };
                let val_op = self.coerce_operand(val_op, ty.clone());
                if let Some(sym) = *name {
                    let lname = self.ctx.interner.resolve(sym).to_string();
                    let local = self.alloc_local(lname, ty);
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

    /// Lower `expr` with an expected concrete target semantic type `target_ty`, applying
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
                let target_mir = self.lower_ty(target_ty);
                self.coerce_operand(op, target_mir)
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
                ) = (self.expr_sema_ty(expr), target_ty)
                    && let (Ty::Array(_, len), Ty::Slice(_)) =
                        (src_inner.as_ref(), dst_inner.as_ref())
                {
                    let dst = self.alloc_temp(MirTy::Slice);
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::MakeSlice {
                            data_ptr: op,
                            len: Operand::ConstInt {
                                value: len.as_u64().unwrap_or(0) as i128,
                                ty: MirTy::usize(self.ptr_width()),
                            },
                        },
                    ));
                    return Operand::Local(dst);
                }
                let target_mir = self.lower_ty(target_ty);
                self.coerce_operand(op, target_mir)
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
                let target_sema = self.expr_sema_ty(target);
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
                if let Ty::Struct(sid, args, cargs) = struct_sema {
                    let field_idx = self.ctx.sema.symbols.structs[sid.0 as usize]
                        .fields
                        .iter()
                        .position(|f| f.name == *field)
                        .unwrap_or(0);
                    let mir_sid = self.ctx.ensure_struct(sid, &args, &cargs);
                    let dst = self.alloc_temp(MirTy::Ptr);
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::FieldAddr {
                            base: base_ptr,
                            container_ty: MirTy::Struct(mir_sid),
                            idx: field_idx as u32,
                        },
                    ));
                    Operand::Local(dst)
                } else {
                    base_ptr
                }
            }

            Expr::TupleIndex { target, index, .. } => {
                let target_sema = self.expr_sema_ty(target);
                let (base_ptr, container_ty) = match &target_sema {
                    Some(Ty::Ref { inner, .. }) => {
                        let ptr = self.lower_expr(target);
                        let cty = self.lower_ty(inner);
                        (ptr, cty)
                    }
                    Some(other) => {
                        let ptr = self.lower_place_addr(target);
                        let cty = self.lower_ty(other);
                        (ptr, cty)
                    }
                    None => {
                        let ptr = self.lower_place_addr(target);
                        let cty = self.expr_mir_ty(target);
                        (ptr, cty)
                    }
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
                let target_sema = self.expr_sema_ty(target);
                let (base_ptr, elem_ty) = match &target_sema {
                    Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                        Ty::Slice(elem) => {
                            let slice_op = self.lower_expr(target);
                            if self.current_block_terminated() {
                                return Operand::Unit;
                            }
                            let ptr_tmp = self.alloc_temp(MirTy::Ptr);
                            self.emit(MirStmt::Assign(ptr_tmp, Rvalue::SlicePtr(slice_op)));
                            let ety = self.lower_ty(elem);
                            (Operand::Local(ptr_tmp), ety)
                        }
                        Ty::Array(elem, _) => {
                            let ptr = self.lower_expr(target);
                            let ety = self.lower_ty(elem);
                            (ptr, ety)
                        }
                        _ => {
                            let ptr = self.lower_expr(target);
                            let ety = self.expr_mir_ty(place);
                            (ptr, ety)
                        }
                    },
                    Some(Ty::Array(elem, _)) | Some(Ty::Slice(elem)) => {
                        let ptr = self.lower_place_addr(target);
                        let ety = self.lower_ty(elem);
                        (ptr, ety)
                    }
                    _ => {
                        let ptr = self.lower_place_addr(target);
                        let ety = self.expr_mir_ty(place);
                        (ptr, ety)
                    }
                };
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let idx_op = self.lower_expr(index);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let idx_op = self.coerce_operand(idx_op, MirTy::usize(self.ptr_width()));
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

            // Rvalue spill fallback (e.g., `&[1, 2, 3]`, `&Point { .. }`, `make_arr()[i]`, `&()`).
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
        inclusive: bool,
    ) -> Operand {
        let usize_ty = MirTy::usize(self.ptr_width());
        let target_sema = self.expr_sema_ty(target);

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
                    let ety = self.lower_ty(elem);
                    (Operand::Local(ptr_tmp), Operand::Local(len_tmp), ety)
                }
                Ty::Array(elem, n) => {
                    let ptr = self.lower_expr(target);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    let ety = self.lower_ty(elem);
                    (
                        ptr,
                        Operand::ConstInt {
                            value: n.as_u64().unwrap_or(0) as i128,
                            ty: usize_ty.clone(),
                        },
                        ety,
                    )
                }
                _ => return Operand::Unit,
            },
            Some(Ty::Array(elem, n)) => {
                let ptr = self.lower_place_addr(target);
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let ety = self.lower_ty(elem);
                (
                    ptr,
                    Operand::ConstInt {
                        value: n.as_u64().unwrap_or(0) as i128,
                        ty: usize_ty.clone(),
                    },
                    ety,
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
                    let ety = self.lower_ty(elem);
                    (Operand::Local(ptr_tmp), Operand::Local(len_tmp), ety)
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
                let hi = self.coerce_operand(v, usize_ty.clone());
                if inclusive {
                    let hi_plus_1 = self.alloc_temp(usize_ty.clone());
                    self.emit(MirStmt::Assign(
                        hi_plus_1,
                        Rvalue::Binary {
                            op: MirBinOp::Add,
                            lhs: hi,
                            rhs: Operand::ConstInt {
                                value: 1,
                                ty: usize_ty.clone(),
                            },
                            ty: usize_ty.clone(),
                            no_wrap: true,
                        },
                    ));
                    Operand::Local(hi_plus_1)
                } else {
                    hi
                }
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
        let ty = match target_ty {
            Some(t) => self.lower_ty(t),
            None => self.expr_mir_ty(expr),
        };

        match expr {
            Expr::IntLit { base, span, .. } => {
                let value = parse_int_lit_i128(self.ctx.sources, *span, *base);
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
            Expr::ByteStringLit { span, .. } => {
                let raw = self.ctx.sources.slice_span(*span);
                let bytes = decode_byte_string_lit(raw);
                let lit_id = self.ctx.intern_byte_literal(bytes);
                Operand::GlobalBytes(lit_id)
            }
            Expr::StringLit { span, .. } => {
                let raw = self.ctx.sources.slice_span(*span);
                let bytes = decode_string_lit(raw).into_bytes();
                let len = bytes.len() as i128;
                let lit_id = self.ctx.intern_byte_literal(bytes);
                let dst = self.alloc_temp(MirTy::Slice);
                self.emit(MirStmt::Assign(
                    dst,
                    Rvalue::MakeSlice {
                        data_ptr: Operand::GlobalBytes(lit_id),
                        len: Operand::ConstInt {
                            value: len,
                            ty: MirTy::usize(self.ptr_width()),
                        },
                    },
                ));
                Operand::Local(dst)
            }
            Expr::Unit { .. } => Operand::Unit,

            // Proof erasure: `proof { ... }` evaluates to `()` with zero emitted code!
            Expr::ProofBlock { .. } => Operand::Unit,

            Expr::Path { id, segments, .. } => {
                if let Some(&DefId::Variant(eid, v_idx)) = self.ctx.sema.expr_defs.get(id) {
                    let expr_enum_args = match self.expr_sema_ty(expr) {
                        Some(Ty::Enum(_, t, c)) => Some((t, c)),
                        _ => None,
                    };
                    let t_from_table = self.subst_expr_type_args(*id);
                    let c_from_table = self.subst_expr_const_args(*id);
                    let type_args = if !t_from_table.is_empty() {
                        t_from_table
                    } else {
                        expr_enum_args
                            .as_ref()
                            .map(|(t, _)| t.clone())
                            .unwrap_or_default()
                    };
                    let const_args = if !c_from_table.is_empty() {
                        c_from_table
                    } else {
                        expr_enum_args
                            .as_ref()
                            .map(|(_, c)| c.clone())
                            .unwrap_or_default()
                    };
                    let mir_eid = self.ctx.ensure_enum(eid, &type_args, &const_args);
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
                } else if let Some(&DefId::ConstParam(idx)) = self.ctx.sema.expr_defs.get(id) {
                    let n = self
                        .const_subst
                        .get(idx as usize)
                        .and_then(|c| c.as_u64())
                        .unwrap_or(0);
                    Operand::ConstInt {
                        value: n as i128,
                        ty: MirTy::usize(self.ptr_width()),
                    }
                } else if let Some(&DefId::Const(cid)) = self.ctx.sema.expr_defs.get(id) {
                    let const_decl = self.ctx.const_decls[cid.0 as usize];
                    let const_ty = self.ctx.sema.symbols.consts[cid.0 as usize].ty.clone();
                    self.lower_expr_as(&const_decl.value, &const_ty)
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
                        let value = parse_int_lit_i128(self.ctx.sources, *span, *base);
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
                    // Sub-slicing: `&base[lo..hi]` / `&base[lo..=hi]` / `&mut base[lo..hi]`.
                    if let Expr::Index { target, index, .. } = operand.as_ref()
                        && let Expr::Range {
                            start,
                            end,
                            inclusive,
                            ..
                        } = index.as_ref()
                    {
                        return self.lower_subslice(
                            target,
                            start.as_deref(),
                            end.as_deref(),
                            *inclusive,
                        );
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
                    match (self.expr_sema_ty(lhs), self.expr_sema_ty(rhs)) {
                        (Some(Ty::IntVar), Some(rt)) if !matches!(rt, Ty::IntVar | Ty::Error) => {
                            self.lower_ty(&rt)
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
                if from == ty {
                    return v;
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
                let target_sema = self.expr_sema_ty(target);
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
                let effective_sema = target_ty.cloned().or_else(|| self.expr_sema_ty(expr));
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
                let effective_sema = target_ty.cloned().or_else(|| self.expr_sema_ty(expr));
                let elem_sema = match &effective_sema {
                    Some(Ty::Array(e, _) | Ty::Slice(e)) => Some(e.as_ref().clone()),
                    _ => None,
                };
                let mut lowered = Vec::with_capacity(elems.len());
                for e in elems {
                    let op = match &elem_sema {
                        Some(et) => self.lower_expr_as(e, et),
                        None => self.lower_expr(e),
                    };
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    lowered.push(op);
                }
                let arr_ty = match &elem_sema {
                    Some(et) => MirTy::Array(Box::new(self.lower_ty(et)), elems.len() as u64),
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
                let effective_sema = target_ty.cloned().or_else(|| self.expr_sema_ty(expr));
                let (elem_sema, len) = match &effective_sema {
                    Some(Ty::Array(e, n)) => (Some(e.as_ref().clone()), n.as_u64().unwrap_or(0)),
                    _ => match self.expr_sema_ty(expr) {
                        Some(Ty::Array(e, n)) => {
                            (Some(e.as_ref().clone()), n.as_u64().unwrap_or(0))
                        }
                        _ => (None, 0),
                    },
                };
                let val = match &elem_sema {
                    Some(et) => self.lower_expr_as(value, et),
                    None => self.lower_expr(value),
                };
                if self.current_block_terminated() {
                    return Operand::Unit;
                }
                let elem_mir_ty = match &elem_sema {
                    Some(et) => self.lower_ty(et),
                    None => self.operand_ty(&val),
                };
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

            Expr::StructLit { id, fields, .. } => {
                let Some(&DefId::Struct(sid)) = self.ctx.sema.expr_defs.get(id) else {
                    return Operand::Unit;
                };
                let expr_struct_args = match self.expr_sema_ty(expr) {
                    Some(Ty::Struct(_, t, c)) => Some((t, c)),
                    _ => None,
                };
                let t_from_table = self.subst_expr_type_args(*id);
                let c_from_table = self.subst_expr_const_args(*id);
                let type_args = if !t_from_table.is_empty() {
                    t_from_table
                } else {
                    expr_struct_args
                        .as_ref()
                        .map(|(t, _)| t.clone())
                        .unwrap_or_default()
                };
                let const_args = if !c_from_table.is_empty() {
                    c_from_table
                } else {
                    expr_struct_args
                        .as_ref()
                        .map(|(_, c)| c.clone())
                        .unwrap_or_default()
                };
                let def_fields: Vec<(Symbol, Ty)> = self.ctx.sema.symbols.structs[sid.0 as usize]
                    .fields
                    .iter()
                    .map(|df| (df.name, df.ty.subst(&type_args, &const_args)))
                    .collect();
                let mut packed: Vec<Option<Operand>> = vec![None; def_fields.len()];
                // Evaluate field expressions in source order, pack in declaration order.
                for f in fields {
                    if let Some((decl_idx, (_, def_ty))) = def_fields
                        .iter()
                        .enumerate()
                        .find(|(_, (fname, _))| *fname == f.name)
                    {
                        let val = self.lower_expr_as(&f.value, def_ty);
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
                let mir_sid = self.ctx.ensure_struct(sid, &type_args, &const_args);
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
                let target_sema = self.expr_sema_ty(target);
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
                        Some(Ty::Struct(sid, _, _)) => {
                            self.ctx.sema.symbols.structs[sid.0 as usize]
                                .fields
                                .iter()
                                .position(|f| f.name == *field)
                                .unwrap_or(0) as u32
                        }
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
                let target_sema = self.expr_sema_ty(target);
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

            Expr::Call {
                id, callee, args, ..
            } => {
                // Tuple enum variant constructor `Enum::Variant(a1, ...)`.
                if let Some(&DefId::Variant(eid, v_idx)) = self.ctx.sema.expr_defs.get(&callee.id())
                {
                    let expr_enum_args = match self.expr_sema_ty(expr) {
                        Some(Ty::Enum(_, t, c)) => Some((t, c)),
                        _ => None,
                    };
                    let type_args = {
                        let a = self.subst_expr_type_args(*id);
                        if !a.is_empty() {
                            a
                        } else {
                            let b = self.subst_expr_type_args(callee.id());
                            if !b.is_empty() {
                                b
                            } else {
                                expr_enum_args
                                    .as_ref()
                                    .map(|(t, _)| t.clone())
                                    .unwrap_or_default()
                            }
                        }
                    };
                    let const_args = {
                        let a = self.subst_expr_const_args(*id);
                        if !a.is_empty() {
                            a
                        } else {
                            let b = self.subst_expr_const_args(callee.id());
                            if !b.is_empty() {
                                b
                            } else {
                                expr_enum_args
                                    .as_ref()
                                    .map(|(_, c)| c.clone())
                                    .unwrap_or_default()
                            }
                        }
                    };
                    let field_tys: Vec<Ty> = self.ctx.sema.symbols.enums[eid.0 as usize].variants
                        [v_idx as usize]
                        .fields
                        .iter()
                        .map(|t| t.subst(&type_args, &const_args))
                        .collect();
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
                    let mir_eid = self.ctx.ensure_enum(eid, &type_args, &const_args);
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

                // Named function call (monomorphic, generic, extern "C", or static trait method).
                let (callee_name, sig_params, is_extern) = if let Some(&DefId::Fn(callee_fid)) =
                    self.ctx.sema.expr_defs.get(&callee.id())
                {
                    let call_type_args = {
                        let a = self.subst_expr_type_args(*id);
                        if !a.is_empty() {
                            a
                        } else {
                            self.subst_expr_type_args(callee.id())
                        }
                    };
                    let call_const_args = {
                        let a = self.subst_expr_const_args(*id);
                        if !a.is_empty() {
                            a
                        } else {
                            self.subst_expr_const_args(callee.id())
                        }
                    };
                    let mono_callee =
                        self.ctx
                            .ensure_fn(callee_fid, &call_type_args, &call_const_args);
                    let params: Vec<(bool, Ty)> = self.ctx.sema.symbols.fns[callee_fid.0 as usize]
                        .params
                        .iter()
                        .map(|p| (p.is_ghost, p.ty.subst(&call_type_args, &call_const_args)))
                        .collect();
                    (mono_callee, Some(params), false)
                } else if let Some(&DefId::ExternFn(efid)) = self
                    .ctx
                    .sema
                    .expr_defs
                    .get(&callee.id())
                    .or_else(|| self.ctx.sema.expr_defs.get(id))
                {
                    let extern_name = self.ctx.ensure_extern_fn(efid);
                    let params: Vec<(bool, Ty)> = self.ctx.sema.symbols.extern_fns[efid.0 as usize]
                        .params
                        .iter()
                        .map(|p| (p.is_ghost, p.ty.clone()))
                        .collect();
                    (extern_name, Some(params), true)
                } else if let Some(&DefId::TraitMethod(tid, midx)) = self
                    .ctx
                    .sema
                    .expr_defs
                    .get(&callee.id())
                    .or_else(|| self.ctx.sema.expr_defs.get(id))
                {
                    let raw_self_ty = self
                        .ctx
                        .sema
                        .expr_type_args
                        .get(id)
                        .and_then(|v| v.first())
                        .or_else(|| {
                            self.ctx
                                .sema
                                .expr_type_args
                                .get(&callee.id())
                                .and_then(|v| v.first())
                        })
                        .cloned();
                    if let Some(target) = raw_self_ty
                        .as_ref()
                        .and_then(|self_ty| self.resolve_mono_trait_method(tid, midx, self_ty))
                    {
                        let params = self.subst_fn_params(
                            target.impl_fn_id,
                            &target.type_args,
                            &target.const_args,
                        );
                        (target.callee_sym, Some(params), false)
                    } else {
                        ("<unresolved_trait_method>".to_string(), None, false)
                    }
                } else {
                    let fallback = match callee.as_ref() {
                        Expr::Path { segments, .. } if segments.len() == 1 => {
                            self.ctx.interner.resolve(segments[0]).to_string()
                        }
                        _ => "<unknown>".to_string(),
                    };
                    (fallback, None, false)
                };

                // Filter out ghost arguments during erasure.
                let mut lowered_args = Vec::new();
                for (i, a) in args.iter().enumerate() {
                    let param = sig_params.as_ref().and_then(|ps| ps.get(i));
                    let is_ghost = param.map(|(g, _)| *g).unwrap_or(false);
                    if !is_ghost {
                        let arg_op = match param {
                            Some((_, pty)) => self.lower_expr_as(a, pty),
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
                        is_extern,
                    },
                ));
                if call_ret_ty == MirTy::Void {
                    Operand::Unit
                } else {
                    Operand::Local(dst)
                }
            }

            Expr::MethodCall {
                id,
                receiver,
                method,
                args,
                ..
            } => {
                // Inherent and static trait method dispatch take priority over built-in `.len()` / `.wrapping_*`.
                let resolved_method = match self.ctx.sema.expr_defs.get(id).copied() {
                    Some(DefId::Fn(callee_fid)) => {
                        let call_targs = self.subst_expr_type_args(*id);
                        let call_cargs = self.subst_expr_const_args(*id);
                        let mono_callee = self.ctx.ensure_fn(callee_fid, &call_targs, &call_cargs);
                        let sig_params: Vec<(bool, Ty)> = self.ctx.sema.symbols.fns
                            [callee_fid.0 as usize]
                            .params
                            .iter()
                            .map(|p| (p.is_ghost, p.ty.subst(&call_targs, &call_cargs)))
                            .collect();
                        Some((mono_callee, sig_params))
                    }
                    Some(DefId::TraitMethod(tid, midx)) => {
                        let raw_self_ty = self
                            .ctx
                            .sema
                            .expr_type_args
                            .get(id)
                            .and_then(|v| v.first())
                            .cloned();
                        raw_self_ty
                            .and_then(|self_ty| self.resolve_mono_trait_method(tid, midx, &self_ty))
                            .map(|target| {
                                let sig_params = self.subst_fn_params(
                                    target.impl_fn_id,
                                    &target.type_args,
                                    &target.const_args,
                                );
                                (target.callee_sym, sig_params)
                            })
                    }
                    _ => None,
                };
                if let Some((mono_callee, sig_params)) = resolved_method {
                    let mut lowered_args = Vec::with_capacity(args.len() + 1);
                    if let Some((is_ghost, p0_ty)) = sig_params.first()
                        && !*is_ghost
                    {
                        let recv_sema = self.expr_sema_ty(receiver);
                        let recv_op = if matches!(p0_ty, Ty::Ref { .. }) {
                            if let Some(Ty::Ref { inner, .. }) = &recv_sema {
                                let mut ptr = self.lower_expr(receiver);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                let mut cur = inner.as_ref();
                                while let Ty::Ref {
                                    inner: next_inner, ..
                                } = cur
                                {
                                    let tmp = self.alloc_temp(MirTy::Ptr);
                                    self.emit(MirStmt::Assign(
                                        tmp,
                                        Rvalue::LoadPtr {
                                            ptr,
                                            ty: MirTy::Ptr,
                                        },
                                    ));
                                    ptr = Operand::Local(tmp);
                                    cur = next_inner.as_ref();
                                }
                                ptr
                            } else {
                                self.lower_place_addr(receiver)
                            }
                        } else if let Some(Ty::Ref { inner, .. }) = &recv_sema {
                            let mut ptr = self.lower_expr(receiver);
                            if self.current_block_terminated() {
                                return Operand::Unit;
                            }
                            let mut cur = inner.as_ref();
                            while let Ty::Ref {
                                inner: next_inner, ..
                            } = cur
                            {
                                let tmp = self.alloc_temp(MirTy::Ptr);
                                self.emit(MirStmt::Assign(
                                    tmp,
                                    Rvalue::LoadPtr {
                                        ptr,
                                        ty: MirTy::Ptr,
                                    },
                                ));
                                ptr = Operand::Local(tmp);
                                cur = next_inner.as_ref();
                            }
                            let val_ty = self.lower_ty(p0_ty);
                            if val_ty == MirTy::Void {
                                Operand::Unit
                            } else {
                                let tmp = self.alloc_temp(val_ty.clone());
                                self.emit(MirStmt::Assign(
                                    tmp,
                                    Rvalue::LoadPtr { ptr, ty: val_ty },
                                ));
                                Operand::Local(tmp)
                            }
                        } else {
                            self.lower_expr_as(receiver, p0_ty)
                        };
                        if self.current_block_terminated() {
                            return Operand::Unit;
                        }
                        lowered_args.push(recv_op);
                    }

                    for (i, a) in args.iter().enumerate() {
                        let param = sig_params.get(i + 1);
                        let is_ghost = param.map(|(g, _)| *g).unwrap_or(false);
                        if !is_ghost {
                            let arg_op = match param {
                                Some((_, pty)) => self.lower_expr_as(a, pty),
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
                            callee: mono_callee,
                            args: lowered_args,
                            ret_ty: call_ret_ty.clone(),
                            is_extern: false,
                        },
                    ));
                    return if call_ret_ty == MirTy::Void {
                        Operand::Unit
                    } else {
                        Operand::Local(dst)
                    };
                }

                let m = self.ctx.interner.resolve(*method);
                if matches!(m, "as_ptr" | "as_mut_ptr") && args.is_empty() {
                    let recv_sema = self.expr_sema_ty(receiver);
                    match recv_sema {
                        Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                            Ty::Slice(_) | Ty::Str => {
                                let recv = self.lower_expr(receiver);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                let dst = self.alloc_temp(MirTy::Ptr);
                                self.emit(MirStmt::Assign(dst, Rvalue::SlicePtr(recv)));
                                return Operand::Local(dst);
                            }
                            Ty::Array(_, _) => {
                                let recv = self.lower_expr(receiver);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                return recv;
                            }
                            _ => {}
                        },
                        Some(Ty::Array(_, _)) => {
                            return self.lower_place_addr(receiver);
                        }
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
                                let dst = self.alloc_temp(MirTy::Ptr);
                                self.emit(MirStmt::Assign(dst, Rvalue::SlicePtr(recv)));
                                return Operand::Local(dst);
                            }
                        }
                        _ => {}
                    }
                }
                if m == "add"
                    && args.len() == 1
                    && let Some(Ty::RawPtr { inner, .. }) = self.expr_sema_ty(receiver)
                {
                    let ptr = self.lower_expr(receiver);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    let offset = self.lower_expr(&args[0]);
                    if self.current_block_terminated() {
                        return Operand::Unit;
                    }
                    let elem_ty = self.lower_ty(&inner);
                    if elem_ty == MirTy::Void {
                        return ptr;
                    }
                    let offset = self.coerce_operand(offset, MirTy::usize(self.ptr_width()));
                    let dst = self.alloc_temp(MirTy::Ptr);
                    self.emit(MirStmt::Assign(
                        dst,
                        Rvalue::IndexAddr {
                            base: ptr,
                            index: offset,
                            elem_ty,
                        },
                    ));
                    return Operand::Local(dst);
                }
                if m == "len" && args.is_empty() {
                    let recv_sema = self.expr_sema_ty(receiver);
                    match recv_sema {
                        Some(Ty::Array(_, n)) => {
                            let _ = self.lower_expr(receiver);
                            if self.current_block_terminated() {
                                return Operand::Unit;
                            }
                            return Operand::ConstInt {
                                value: n.as_u64().unwrap_or(0) as i128,
                                ty: MirTy::usize(self.ptr_width()),
                            };
                        }
                        Some(Ty::Ref { inner, .. }) => match inner.as_ref() {
                            Ty::Array(_, n) => {
                                let _ = self.lower_expr(receiver);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                return Operand::ConstInt {
                                    value: n.as_u64().unwrap_or(0) as i128,
                                    ty: MirTy::usize(self.ptr_width()),
                                };
                            }
                            Ty::Slice(_) | Ty::Str => {
                                let recv = self.lower_expr(receiver);
                                if self.current_block_terminated() {
                                    return Operand::Unit;
                                }
                                let dst = self.alloc_temp(MirTy::usize(self.ptr_width()));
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
                                let dst = self.alloc_temp(MirTy::usize(self.ptr_width()));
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

                let branch_target = target_ty.cloned().or_else(|| self.expr_sema_ty(expr));
                let res_mir_ty = match &branch_target {
                    Some(t) => self.lower_ty(t),
                    None => ty,
                };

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
                let scrut_sema_ty = self.expr_sema_ty(scrutinee).unwrap_or(Ty::Error);
                let scrut_mir_ty = self.lower_ty(&scrut_sema_ty);
                let scrut_val = if scrut_mir_ty != MirTy::Void {
                    let s_loc = self.alloc_temp(scrut_mir_ty);
                    self.emit(MirStmt::Assign(s_loc, Rvalue::Use(scrut_op)));
                    Operand::Local(s_loc)
                } else {
                    Operand::Unit
                };

                let arm_target = target_ty.cloned().or_else(|| self.expr_sema_ty(expr));
                let res_mir_ty = match &arm_target {
                    Some(t) => self.lower_ty(t),
                    None => ty,
                };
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
                let local_ty = self.lower_ty(sema_ty);
                let lname = self.ctx.interner.resolve(*name).to_string();
                let local = self.alloc_local(lname, local_ty.clone());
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
                let int_val = parse_int_pattern_i128(self.ctx.sources, *span, *base, *neg);
                let int_ty = self.lower_ty(sema_ty);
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
                    let elem_mir_ty = self.lower_ty(&elem_sema);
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

            Pattern::Variant { fields, span, .. } => {
                let Some(&(eid, v_idx)) = self.ctx.sema.pat_variants.get(span) else {
                    return;
                };
                let (enum_targs, enum_cargs): (Vec<Ty>, Vec<ConstVal>) = match sema_ty {
                    Ty::Enum(_, args, cargs) => (args.clone(), cargs.clone()),
                    _ => (Vec::new(), Vec::new()),
                };
                let mir_eid = self.ctx.ensure_enum(eid, &enum_targs, &enum_cargs);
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

                let field_tys: Vec<Ty> = self.ctx.sema.symbols.enums[eid.0 as usize].variants
                    [v_idx as usize]
                    .fields
                    .iter()
                    .map(|t| t.subst(&enum_targs, &enum_cargs))
                    .collect();
                for (f_idx, sub_pat) in fields.iter().enumerate() {
                    let f_sema = field_tys.get(f_idx).cloned().unwrap_or(Ty::Error);
                    let f_mir_ty = self.lower_ty(&f_sema);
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

fn parse_int_lit_i128(
    sources: &dyn SourceProvider,
    span: diagnostics::Span,
    base: IntBase,
) -> i128 {
    let raw = sources.slice_span(span);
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

fn parse_int_pattern_i128(
    sources: &dyn SourceProvider,
    span: diagnostics::Span,
    base: IntBase,
    neg: bool,
) -> i128 {
    let raw = sources.slice_span(span);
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
