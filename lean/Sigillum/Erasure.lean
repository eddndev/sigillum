import Sigillum.Typing

namespace Sigillum

mutual

/--
Syntactic proof erasure `erase : CoreExpr → BareExpr` (Section 3.4).

Strips all `Spec`, `Proof`, `ghost`, `assert`, `matchSpec`, and `@` constructs before
MIR lowering. Because `BareExpr` cannot syntactically represent ghost/proof nodes,
erasure is guaranteed by type construction.
-/
def erase : CoreExpr → BareExpr
  | .unitVal => .unitVal
  | .boolVal b => .boolVal b
  | .intVal v => .intVal v
  | .var x => .var x
  | .ghostVar _ => .unitVal
  | .view _ => .unitVal
  | .binOp op lhs rhs => .binOp op (erase lhs) (erase rhs)
  | .structLit fields => .structLit (eraseList fields)
  | .fieldProj expr idx => .fieldProj (erase expr) idx
  | .enumCtor tag payload => .enumCtor tag (eraseList payload)
  | .matchEnum scrut arms => .matchEnum (erase scrut) (eraseArms arms)
  | .matchSpec _ _ => .unitVal
  | .letExec x _ rhs body => .letExec x (erase rhs) (erase body)
  | .letGhost _ _ _ body => erase body
  | .assign x rhs => .assign x (erase rhs)
  | .borrowShared r x body => .borrowShared r x (erase body)
  | .borrowMut m x body => .borrowMut m x (erase body)
  | .ifExpr cond thn els => .ifExpr (erase cond) (erase thn) (erase els)
  | .assertStmt _ next => erase next
  | .proofBlock _ next => erase next
  | .seq e1 e2 => .seq (erase e1) (erase e2)

/-- Element-wise proof erasure on struct field / enum payload expression lists. -/
def eraseList : List CoreExpr → List BareExpr
  | [] => []
  | e :: es => erase e :: eraseList es

/-- Arm-wise proof erasure on executable `match` arms. -/
def eraseArms : List CoreArm → List BareArm
  | [] => []
  | .mk binders body :: rest => .mk binders (erase body) :: eraseArms rest

end

/-- Exact correspondence between arm lookup before and after `eraseArms`. -/
theorem eraseArms_getElem?_iff (arms : List CoreArm) (tag : Nat)
    (binders : List VarId) (bBody : BareExpr) :
    (eraseArms arms)[tag]? = some (BareArm.mk binders bBody) ↔
    ∃ cBody, arms[tag]? = some (CoreArm.mk binders cBody) ∧ erase cBody = bBody := by
  induction arms generalizing tag with
  | nil =>
      simp [eraseArms]
  | cons arm rest ih =>
      cases arm with
      | mk bs cb =>
          cases tag with
          | zero =>
              simp only [eraseArms, List.getElem?_cons_zero, Option.some.injEq,
                BareArm.mk.injEq, CoreArm.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩
                exact ⟨cb, ⟨rfl, rfl⟩, rfl⟩
              · rintro ⟨cb', ⟨rfl, rfl⟩, rfl⟩
                exact ⟨rfl, rfl⟩
          | succ k =>
              simp only [eraseArms, List.getElem?_cons_succ]
              exact ih k

mutual

/--
Type-Preserving Erasure Theorem:
Erasing any well-typed `Mode.exec` expression produces a well-typed `BareExpr`
with the exact same executable type `ty` and post-permission environment `Δ'`.
-/
theorem erase_preserves_typing
    {Γ Δ G e ty Δ'}
    (h : HasType Γ Δ G .exec e (.exec ty) Δ') :
    HasTypeBare Γ Δ (erase e) ty Δ' := by
  generalize hm : Mode.exec = μ at h
  generalize hmt : ModalTy.exec ty = mt at h
  match h with
  | .unitVal =>
      subst hm
      simp only [unitModalTy, ModalTy.exec.injEq] at hmt
      subst hmt
      exact .bareUnitVal
  | .boolVal =>
      subst hm
      simp only [boolModalTy, ModalTy.exec.injEq] at hmt
      subst hmt
      exact .bareBoolVal
  | .intValExec =>
      cases hmt
      exact .bareIntVal
  | .intValSpec hne =>
      exact absurd hm.symm hne
  | .varCopy hΓ hcopy hperm =>
      cases hmt
      exact .bareVarCopy hΓ hcopy hperm
  | .varMove hΓ hmove hown =>
      cases hmt
      exact .bareVarMove hΓ hmove hown
  | .ghostVar hne _ =>
      exact absurd hm.symm hne
  | .view hne _ _ =>
      exact absurd hm.symm hne
  | .binOp h1 h2 hbin =>
      subst hm
      subst hmt
      cases hbin with
      | execArith hop =>
          exact .bareBinOp (erase_preserves_typing h1) (erase_preserves_typing h2) (.arith hop)
      | execCmp hop =>
          exact .bareBinOp (erase_preserves_typing h1) (erase_preserves_typing h2) (.cmp hop)
      | execBoolEq =>
          exact .bareBinOp (erase_preserves_typing h1) (erase_preserves_typing h2) .boolEq
  | .structLitExec hfields =>
      cases hmt
      exact .bareStructLit (eraseList_preserves_typing hfields)
  | .structLitSpec hne _ =>
      exact absurd hm.symm hne
  | .fieldProjExec hexpr hidx =>
      cases hmt
      exact .bareFieldProj (erase_preserves_typing hexpr) hidx
  | .fieldProjSpec hne _ _ =>
      exact absurd hm.symm hne
  | .enumCtorExec htag hpayload =>
      cases hmt
      exact .bareEnumCtor htag (eraseList_preserves_typing hpayload)
  | .enumCtorSpec hne _ _ =>
      exact absurd hm.symm hne
  | .matchEnum hscrut harms =>
      cases hmt
      exact .bareMatchEnum (erase_preserves_typing hscrut) (eraseArms_preserves_typing harms)
  | .matchSpec hne _ _ =>
      exact absurd hm.symm hne
  | .letExec hrhs hbody =>
      cases hmt
      exact .bareLetExec (erase_preserves_typing hrhs) (erase_preserves_typing hbody)
  | .letGhost _ hbody =>
      subst hm
      subst hmt
      dsimp [erase]
      exact erase_preserves_typing hbody
  | .assign hΓ hrhs hown =>
      cases hmt
      exact .bareAssign hΓ (erase_preserves_typing hrhs) hown
  | .borrowShared hne hΓ hperm hbody =>
      cases hmt
      exact .bareBorrowShared hne hΓ hperm (erase_preserves_typing hbody)
  | .borrowMut hne hΓ hown hbody =>
      cases hmt
      exact .bareBorrowMut hne hΓ hown (erase_preserves_typing hbody)
  | .ifExpr hc ht he =>
      subst hm
      subst hmt
      exact .bareIfExpr (erase_preserves_typing hc)
        (erase_preserves_typing ht) (erase_preserves_typing he)
  | .assertStmt _ hnext =>
      subst hm
      subst hmt
      dsimp [erase]
      exact erase_preserves_typing hnext
  | .proofBlock _ hnext =>
      subst hm
      subst hmt
      dsimp [erase]
      exact erase_preserves_typing hnext
  | .seq h1 h2 =>
      subst hm
      subst hmt
      obtain ⟨t1, rfl⟩ := exec_mode_has_exec_ty h1
      exact .bareSeq (erase_preserves_typing h1) (erase_preserves_typing h2)

theorem eraseList_preserves_typing
    {Γ Δ G es ts Δ'}
    (h : HasTypeList Γ Δ G .exec es (mapExecTys ts) Δ') :
    HasTypeBareList Γ Δ (eraseList es) ts Δ' := by
  generalize hm : Mode.exec = μ at h
  generalize hmt : mapExecTys ts = mts at h
  match h with
  | .fieldsNil =>
      cases ts with
      | nil => exact .bareFieldsNil
      | cons _ _ => simp [mapExecTys] at hmt
  | .fieldsCons h1 h2 =>
      subst hm
      cases ts with
      | nil => simp [mapExecTys] at hmt
      | cons t ts' =>
          simp only [mapExecTys, List.map_cons, List.cons.injEq] at hmt
          rcases hmt with ⟨rfl, rfl⟩
          exact .bareFieldsCons (erase_preserves_typing h1) (eraseList_preserves_typing h2)

theorem eraseArms_preserves_typing
    {Γ Δ G vs arms resTy Δ'}
    (h : HasTypeExecArms Γ Δ G vs arms resTy Δ') :
    HasTypeBareArms Γ Δ vs (eraseArms arms) resTy Δ' := by
  match h with
  | .execArmsEmpty =>
      exact .bareArmsEmpty
  | .execArmsOne hlen hbody =>
      exact .bareArmsOne hlen (erase_preserves_typing hbody)
  | .execArmsCons hlen hbody hrest htail =>
      exact .bareArmsCons hlen (erase_preserves_typing hbody) hrest
        (eraseArms_preserves_typing htail)

end

/-- Physical machine store (`Exec` variables -> runtime `Val` values). -/
abbrev Store := VarId → Val

/-- Erased logical ghost store (`Ghost` variables -> mathematical `Val` values). -/
abbrev GhostStore := GhostVarId → Val

def updateStore (s : Store) (x : VarId) (v : Val) : Store :=
  fun y => if y = x then v else s y

def updateGhostStore (ρ : GhostStore) (g : GhostVarId) (v : Val) : GhostStore :=
  fun y => if y = g then v else ρ y

/-- Bind multiple executable pattern variables to payload values left-to-right. -/
def bindStoreMany (s : Store) : List VarId → List Val → Store
  | x :: xs, v :: vs => bindStoreMany (updateStore s x v) xs vs
  | _, _ => s

/-- Restore pattern-bound executable variables back to their outer `sBefore` bindings. -/
def restoreStoreMany (sAfter sBefore : Store) : List VarId → Store
  | [] => sAfter
  | x :: xs => restoreStoreMany (updateStore sAfter x (sBefore x)) sBefore xs

/-- Bind multiple ghost pattern variables to payload values left-to-right. -/
def bindGhostMany (ρ : GhostStore) : List GhostVarId → List Val → GhostStore
  | g :: gs, v :: vs => bindGhostMany (updateGhostStore ρ g v) gs vs
  | _, _ => ρ

/-- Restore pattern-bound ghost variables back to their outer `ρBefore` bindings. -/
def restoreGhostMany (ρAfter ρBefore : GhostStore) : List GhostVarId → GhostStore
  | [] => ρAfter
  | g :: gs => restoreGhostMany (updateGhostStore ρAfter g (ρBefore g)) ρBefore gs

/-- Structured binary operator evaluation over `Val`. -/
def evalBinOp (op : BinOp) (v1 v2 : Val) : Val :=
  match op with
  | .add => .int (v1.asInt + v2.asInt)
  | .sub => .int (v1.asInt - v2.asInt)
  | .mul => .int (v1.asInt * v2.asInt)
  | .eq => .bool (Val.beq v1 v2)
  | .lt => .bool (decide (v1.asInt < v2.asInt))
  | .le => .bool (decide (v1.asInt ≤ v2.asInt))

mutual

/--
Instrumented big-step operational semantics `EvalCore s ρ e s' ρ' v`.
Executes both physical state `s` and ghost/assertion/proof state `ρ`,
including structs, field projections, enum constructors, and pattern matching.
-/
inductive EvalCore : Store → GhostStore → CoreExpr → Store → GhostStore → Val → Prop where
  | unitVal {s ρ} :
      EvalCore s ρ .unitVal s ρ .unit

  | boolVal {s ρ b} :
      EvalCore s ρ (.boolVal b) s ρ (.bool b)

  | intVal {s ρ v} :
      EvalCore s ρ (.intVal v) s ρ (.int v)

  | var {s ρ x} :
      EvalCore s ρ (.var x) s ρ (s x)

  | ghostVar {s ρ g} :
      EvalCore s ρ (.ghostVar g) s ρ (ρ g)

  | view {s ρ x} :
      EvalCore s ρ (.view x) s ρ (s x)

  | binOp {s ρ s1 ρ1 s2 ρ2 op lhs rhs v1 v2} :
      EvalCore s ρ lhs s1 ρ1 v1 →
      EvalCore s1 ρ1 rhs s2 ρ2 v2 →
      EvalCore s ρ (.binOp op lhs rhs) s2 ρ2 (evalBinOp op v1 v2)

  | structLit {s ρ s1 ρ1 fields vals} :
      EvalCoreList s ρ fields s1 ρ1 vals →
      EvalCore s ρ (.structLit fields) s1 ρ1 (.structVal vals)

  | fieldProj {s ρ s1 ρ1 expr idx fields v} :
      EvalCore s ρ expr s1 ρ1 (.structVal fields) →
      fields[idx]? = some v →
      EvalCore s ρ (.fieldProj expr idx) s1 ρ1 v

  | enumCtor {s ρ s1 ρ1 tag payload vals} :
      EvalCoreList s ρ payload s1 ρ1 vals →
      EvalCore s ρ (.enumCtor tag payload) s1 ρ1 (.enumVal tag vals)

  | matchEnum {s ρ s1 ρ1 s2 ρ2 scrut arms tag vals binders body v} :
      EvalCore s ρ scrut s1 ρ1 (.enumVal tag vals) →
      arms[tag]? = some (CoreArm.mk binders body) →
      binders.length = vals.length →
      EvalCore (bindStoreMany s1 binders vals) ρ1 body s2 ρ2 v →
      EvalCore s ρ (.matchEnum scrut arms) (restoreStoreMany s2 s1 binders) ρ2 v

  | matchSpec {s ρ s1 ρ1 s2 ρ2 scrut arms tag vals binders body v} :
      EvalCore s ρ scrut s1 ρ1 (.enumVal tag vals) →
      arms[tag]? = some (SpecArm.mk binders body) →
      binders.length = vals.length →
      EvalCore s1 (bindGhostMany ρ1 binders vals) body s2 ρ2 v →
      EvalCore s ρ (.matchSpec scrut arms) s2 (restoreGhostMany ρ2 ρ1 binders) v

  | letExec {s ρ s1 ρ1 s2 ρ2 x ty rhs body v1 v2} :
      EvalCore s ρ rhs s1 ρ1 v1 →
      EvalCore (updateStore s1 x v1) ρ1 body s2 ρ2 v2 →
      EvalCore s ρ (.letExec x ty rhs body) (updateStore s2 x (s1 x)) ρ2 v2

  | letGhost {s ρ s1 ρ1 s2 ρ2 g sort rhs body v1 v2} :
      EvalCore s ρ rhs s1 ρ1 v1 →
      EvalCore s1 (updateGhostStore ρ1 g v1) body s2 ρ2 v2 →
      EvalCore s ρ (.letGhost g sort rhs body) s2 (updateGhostStore ρ2 g (ρ1 g)) v2

  | assign {s ρ s1 ρ1 x rhs v} :
      EvalCore s ρ rhs s1 ρ1 v →
      EvalCore s ρ (.assign x rhs) (updateStore s1 x v) ρ1 .unit

  | borrowShared {s ρ s1 ρ1 r x body v} :
      EvalCore (updateStore s r (s x)) ρ body s1 ρ1 v →
      EvalCore s ρ (.borrowShared r x body) (updateStore s1 r (s r)) ρ1 v

  /-- Functional Loan-Restore: mutating `m` updates `m`, and `EndBorrow` restores `x := s1 m`. -/
  | borrowMut {s ρ s1 ρ1 m x body v} :
      EvalCore (updateStore s m (s x)) ρ body s1 ρ1 v →
      EvalCore s ρ (.borrowMut m x body)
        (updateStore (updateStore s1 m (s m)) x (s1 m)) ρ1 v

  | ifTrue {s ρ s1 ρ1 s2 ρ2 cond thn els vt} :
      EvalCore s ρ cond s1 ρ1 (.bool true) →
      EvalCore s1 ρ1 thn s2 ρ2 vt →
      EvalCore s ρ (.ifExpr cond thn els) s2 ρ2 vt

  | ifFalse {s ρ s1 ρ1 s2 ρ2 cond thn els ve} :
      EvalCore s ρ cond s1 ρ1 (.bool false) →
      EvalCore s1 ρ1 els s2 ρ2 ve →
      EvalCore s ρ (.ifExpr cond thn els) s2 ρ2 ve

  | assertStmt {s ρ s1 ρ1 s2 ρ2 pred next v} :
      EvalCore s ρ pred s1 ρ1 (.bool true) →
      EvalCore s1 ρ1 next s2 ρ2 v →
      EvalCore s ρ (.assertStmt pred next) s2 ρ2 v

  | proofBlock {s ρ s1 ρ1 s2 ρ2 proofBody next vp v} :
      EvalCore s ρ proofBody s1 ρ1 vp →
      EvalCore s1 ρ1 next s2 ρ2 v →
      EvalCore s ρ (.proofBlock proofBody next) s2 ρ2 v

  | seq {s ρ s1 ρ1 s2 ρ2 e1 e2 v1 v2} :
      EvalCore s ρ e1 s1 ρ1 v1 →
      EvalCore s1 ρ1 e2 s2 ρ2 v2 →
      EvalCore s ρ (.seq e1 e2) s2 ρ2 v2

/-- Left-to-right big-step evaluation of core expression lists. -/
inductive EvalCoreList : Store → GhostStore → List CoreExpr → Store → GhostStore → List Val → Prop where
  | listNil {s ρ} :
      EvalCoreList s ρ [] s ρ []
  | listCons {s ρ s1 ρ1 s2 ρ2 e es v vs} :
      EvalCore s ρ e s1 ρ1 v →
      EvalCoreList s1 ρ1 es s2 ρ2 vs →
      EvalCoreList s ρ (e :: es) s2 ρ2 (v :: vs)

end

mutual

/--
Bare-metal big-step operational semantics `EvalBare s b s' v`.
Operates exclusively on physical store `s` with zero ghost state and zero runtime checks.
-/
inductive EvalBare : Store → BareExpr → Store → Val → Prop where
  | unitVal {s} :
      EvalBare s .unitVal s .unit

  | boolVal {s b} :
      EvalBare s (.boolVal b) s (.bool b)

  | intVal {s v} :
      EvalBare s (.intVal v) s (.int v)

  | var {s x} :
      EvalBare s (.var x) s (s x)

  | binOp {s s1 s2 op lhs rhs v1 v2} :
      EvalBare s lhs s1 v1 →
      EvalBare s1 rhs s2 v2 →
      EvalBare s (.binOp op lhs rhs) s2 (evalBinOp op v1 v2)

  | structLit {s s1 fields vals} :
      EvalBareList s fields s1 vals →
      EvalBare s (.structLit fields) s1 (.structVal vals)

  | fieldProj {s s1 expr idx fields v} :
      EvalBare s expr s1 (.structVal fields) →
      fields[idx]? = some v →
      EvalBare s (.fieldProj expr idx) s1 v

  | enumCtor {s s1 tag payload vals} :
      EvalBareList s payload s1 vals →
      EvalBare s (.enumCtor tag payload) s1 (.enumVal tag vals)

  | matchEnum {s s1 s2 scrut arms tag vals binders body v} :
      EvalBare s scrut s1 (.enumVal tag vals) →
      arms[tag]? = some (BareArm.mk binders body) →
      binders.length = vals.length →
      EvalBare (bindStoreMany s1 binders vals) body s2 v →
      EvalBare s (.matchEnum scrut arms) (restoreStoreMany s2 s1 binders) v

  | letExec {s s1 s2 x rhs body v1 v2} :
      EvalBare s rhs s1 v1 →
      EvalBare (updateStore s1 x v1) body s2 v2 →
      EvalBare s (.letExec x rhs body) (updateStore s2 x (s1 x)) v2

  | assign {s s1 x rhs v} :
      EvalBare s rhs s1 v →
      EvalBare s (.assign x rhs) (updateStore s1 x v) .unit

  | borrowShared {s s1 r x body v} :
      EvalBare (updateStore s r (s x)) body s1 v →
      EvalBare s (.borrowShared r x body) (updateStore s1 r (s r)) v

  | borrowMut {s s1 m x body v} :
      EvalBare (updateStore s m (s x)) body s1 v →
      EvalBare s (.borrowMut m x body)
        (updateStore (updateStore s1 m (s m)) x (s1 m)) v

  | ifTrue {s s1 s2 cond thn els vt} :
      EvalBare s cond s1 (.bool true) →
      EvalBare s1 thn s2 vt →
      EvalBare s (.ifExpr cond thn els) s2 vt

  | ifFalse {s s1 s2 cond thn els ve} :
      EvalBare s cond s1 (.bool false) →
      EvalBare s1 els s2 ve →
      EvalBare s (.ifExpr cond thn els) s2 ve

  | seq {s s1 s2 e1 e2 v1 v2} :
      EvalBare s e1 s1 v1 →
      EvalBare s1 e2 s2 v2 →
      EvalBare s (.seq e1 e2) s2 v2

/-- Left-to-right bare-metal evaluation of expression lists. -/
inductive EvalBareList : Store → List BareExpr → Store → List Val → Prop where
  | listNil {s} :
      EvalBareList s [] s []
  | listCons {s s1 s2 e es v vs} :
      EvalBare s e s1 v →
      EvalBareList s1 es s2 vs →
      EvalBareList s (e :: es) s2 (v :: vs)

end

mutual

/--
Ghost-safety condition guaranteeing that every erased `letGhost`, `assertStmt`, and
`proofBlock` embedded inside an `Exec` program terminates (and assertions hold).
This is the exact semantic hypothesis discharged by static verification (`VCGen`)
needed for backward erasure refinement (`evalBare_implies_evalCore`).
-/
inductive GhostSafe : CoreExpr → Prop where
  | unitVal : GhostSafe .unitVal
  | boolVal {b} : GhostSafe (.boolVal b)
  | intVal {v} : GhostSafe (.intVal v)
  | var {x} : GhostSafe (.var x)
  | binOp {op lhs rhs} :
      GhostSafe lhs → GhostSafe rhs → GhostSafe (.binOp op lhs rhs)
  | structLit {fields} :
      GhostSafeList fields → GhostSafe (.structLit fields)
  | fieldProj {expr idx} :
      GhostSafe expr → GhostSafe (.fieldProj expr idx)
  | enumCtor {tag payload} :
      GhostSafeList payload → GhostSafe (.enumCtor tag payload)
  | matchEnum {scrut arms} :
      GhostSafe scrut →
      (∀ (tag : Nat) binders body, arms[tag]? = some (CoreArm.mk binders body) → GhostSafe body) →
      GhostSafe (.matchEnum scrut arms)
  | letExec {x ty rhs body} :
      GhostSafe rhs → GhostSafe body → GhostSafe (.letExec x ty rhs body)
  | letGhost {g sort rhs body} :
      (∀ s ρ, ∃ s1 ρ1 v1, EvalCore s ρ rhs s1 ρ1 v1) →
      GhostSafe body →
      GhostSafe (.letGhost g sort rhs body)
  | assign {x rhs} :
      GhostSafe rhs → GhostSafe (.assign x rhs)
  | borrowShared {r x body} :
      GhostSafe body → GhostSafe (.borrowShared r x body)
  | borrowMut {m x body} :
      GhostSafe body → GhostSafe (.borrowMut m x body)
  | ifExpr {cond thn els} :
      GhostSafe cond → GhostSafe thn → GhostSafe els → GhostSafe (.ifExpr cond thn els)
  | assertStmt {pred next} :
      (∀ s ρ, ∃ s1 ρ1, EvalCore s ρ pred s1 ρ1 (.bool true)) →
      GhostSafe next →
      GhostSafe (.assertStmt pred next)
  | proofBlock {proofBody next} :
      (∀ s ρ, ∃ s1 ρ1 vp, EvalCore s ρ proofBody s1 ρ1 vp) →
      GhostSafe next →
      GhostSafe (.proofBlock proofBody next)
  | seq {e1 e2} :
      GhostSafe e1 → GhostSafe e2 → GhostSafe (.seq e1 e2)

/-- Element-wise ghost-safety for expression lists. -/
inductive GhostSafeList : List CoreExpr → Prop where
  | safeNil : GhostSafeList []
  | safeCons {e es} : GhostSafe e → GhostSafeList es → GhostSafeList (e :: es)

end

mutual

/-- Canonical embedding of an already-erased `BareExpr` back into `CoreExpr`. -/
def embedBare : BareExpr → CoreExpr
  | .unitVal => .unitVal
  | .boolVal b => .boolVal b
  | .intVal v => .intVal v
  | .var x => .var x
  | .binOp op lhs rhs => .binOp op (embedBare lhs) (embedBare rhs)
  | .structLit fields => .structLit (embedBareList fields)
  | .fieldProj expr idx => .fieldProj (embedBare expr) idx
  | .enumCtor tag payload => .enumCtor tag (embedBareList payload)
  | .matchEnum scrut arms => .matchEnum (embedBare scrut) (embedBareArms arms)
  | .letExec x rhs body => .letExec x .unit (embedBare rhs) (embedBare body)
  | .assign x rhs => .assign x (embedBare rhs)
  | .borrowShared r x body => .borrowShared r x (embedBare body)
  | .borrowMut m x body => .borrowMut m x (embedBare body)
  | .ifExpr cond thn els => .ifExpr (embedBare cond) (embedBare thn) (embedBare els)
  | .seq e1 e2 => .seq (embedBare e1) (embedBare e2)

def embedBareList : List BareExpr → List CoreExpr
  | [] => []
  | e :: es => embedBare e :: embedBareList es

def embedBareArms : List BareArm → List CoreArm
  | [] => []
  | .mk binders body :: rest => .mk binders (embedBare body) :: embedBareArms rest

end

mutual

/-- Erasing an embedded `BareExpr` is the identity (`erase ∘ embedBare = id`). -/
theorem erase_embedBare : ∀ b : BareExpr, erase (embedBare b) = b
  | .unitVal => rfl
  | .boolVal _ => rfl
  | .intVal _ => rfl
  | .var _ => rfl
  | .binOp _ lhs rhs => by simp [embedBare, erase, erase_embedBare lhs, erase_embedBare rhs]
  | .structLit fields => by simp [embedBare, erase, eraseList_embedBareList fields]
  | .fieldProj expr _ => by simp [embedBare, erase, erase_embedBare expr]
  | .enumCtor _ payload => by simp [embedBare, erase, eraseList_embedBareList payload]
  | .matchEnum scrut arms => by
      simp [embedBare, erase, erase_embedBare scrut, eraseArms_embedBareArms arms]
  | .letExec _ rhs body => by simp [embedBare, erase, erase_embedBare rhs, erase_embedBare body]
  | .assign _ rhs => by simp [embedBare, erase, erase_embedBare rhs]
  | .borrowShared _ _ body => by simp [embedBare, erase, erase_embedBare body]
  | .borrowMut _ _ body => by simp [embedBare, erase, erase_embedBare body]
  | .ifExpr cond thn els => by
      simp [embedBare, erase, erase_embedBare cond, erase_embedBare thn, erase_embedBare els]
  | .seq e1 e2 => by simp [embedBare, erase, erase_embedBare e1, erase_embedBare e2]

theorem eraseList_embedBareList : ∀ bs : List BareExpr, eraseList (embedBareList bs) = bs
  | [] => rfl
  | b :: bs => by simp [embedBareList, eraseList, erase_embedBare b, eraseList_embedBareList bs]

theorem eraseArms_embedBareArms : ∀ arms : List BareArm, eraseArms (embedBareArms arms) = arms
  | [] => rfl
  | .mk _ body :: rest => by
      simp [embedBareArms, eraseArms, erase_embedBare body, eraseArms_embedBareArms rest]

end

mutual

/-- Every pure `BareExpr` embedded into `CoreExpr` is trivially `GhostSafe`. -/
theorem embedBare_ghostSafe : ∀ b : BareExpr, GhostSafe (embedBare b)
  | .unitVal => .unitVal
  | .boolVal _ => .boolVal
  | .intVal _ => .intVal
  | .var _ => .var
  | .binOp _ lhs rhs => .binOp (embedBare_ghostSafe lhs) (embedBare_ghostSafe rhs)
  | .structLit fields => .structLit (embedBareList_ghostSafe fields)
  | .fieldProj expr _ => .fieldProj (embedBare_ghostSafe expr)
  | .enumCtor _ payload => .enumCtor (embedBareList_ghostSafe payload)
  | .matchEnum scrut arms =>
      .matchEnum (embedBare_ghostSafe scrut) (embedBareArms_ghostSafe arms)
  | .letExec _ rhs body => .letExec (embedBare_ghostSafe rhs) (embedBare_ghostSafe body)
  | .assign _ rhs => .assign (embedBare_ghostSafe rhs)
  | .borrowShared _ _ body => .borrowShared (embedBare_ghostSafe body)
  | .borrowMut _ _ body => .borrowMut (embedBare_ghostSafe body)
  | .ifExpr cond thn els =>
      .ifExpr (embedBare_ghostSafe cond) (embedBare_ghostSafe thn) (embedBare_ghostSafe els)
  | .seq e1 e2 => .seq (embedBare_ghostSafe e1) (embedBare_ghostSafe e2)

theorem embedBareList_ghostSafe : ∀ bs : List BareExpr, GhostSafeList (embedBareList bs)
  | [] => .safeNil
  | b :: bs => .safeCons (embedBare_ghostSafe b) (embedBareList_ghostSafe bs)

theorem embedBareArms_ghostSafe :
    ∀ (arms : List BareArm) (tag : Nat) (binders : List VarId) (body : CoreExpr),
      (embedBareArms arms)[tag]? = some (CoreArm.mk binders body) → GhostSafe body
  | [], _, _, _, h => by simp [embedBareArms] at h
  | .mk bs b :: rest, tag, binders, body, h => by
      cases tag with
      | zero =>
          simp only [embedBareArms, List.getElem?_cons_zero, Option.some.injEq,
            CoreArm.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact embedBare_ghostSafe b
      | succ k =>
          simp only [embedBareArms, List.getElem?_cons_succ] at h
          exact embedBareArms_ghostSafe rest k binders body h

end

mutual

/-- Bare-metal erased execution is completely deterministic. -/
theorem evalBare_deterministic {s b s1 v1 s2 v2}
    (h1 : EvalBare s b s1 v1) (h2 : EvalBare s b s2 v2) :
    s1 = s2 ∧ v1 = v2 := by
  match h1, h2 with
  | .unitVal, .unitVal => exact ⟨rfl, rfl⟩
  | .boolVal, .boolVal => exact ⟨rfl, rfl⟩
  | .intVal, .intVal => exact ⟨rfl, rfl⟩
  | .var, .var => exact ⟨rfl, rfl⟩
  | .binOp h1l h1r, .binOp h2l h2r =>
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1l h2l
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1r h2r
      exact ⟨rfl, rfl⟩
  | .structLit h1f, .structLit h2f =>
      obtain ⟨rfl, rfl⟩ := evalBareList_deterministic h1f h2f
      exact ⟨rfl, rfl⟩
  | .fieldProj h1e h1i, .fieldProj h2e h2i =>
      obtain ⟨rfl, hval⟩ := evalBare_deterministic h1e h2e
      cases hval
      rw [h1i] at h2i
      cases h2i
      exact ⟨rfl, rfl⟩
  | .enumCtor h1p, .enumCtor h2p =>
      obtain ⟨rfl, rfl⟩ := evalBareList_deterministic h1p h2p
      exact ⟨rfl, rfl⟩
  | .matchEnum h1s h1a _ h1b, .matchEnum h2s h2a _ h2b =>
      obtain ⟨rfl, hval⟩ := evalBare_deterministic h1s h2s
      cases hval
      rw [h1a] at h2a
      cases h2a
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1b h2b
      exact ⟨rfl, rfl⟩
  | .letExec h1r h1b, .letExec h2r h2b =>
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1r h2r
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1b h2b
      exact ⟨rfl, rfl⟩
  | .assign h1r, .assign h2r =>
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1r h2r
      exact ⟨rfl, rfl⟩
  | .borrowShared h1b, .borrowShared h2b =>
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1b h2b
      exact ⟨rfl, rfl⟩
  | .borrowMut h1b, .borrowMut h2b =>
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1b h2b
      exact ⟨rfl, rfl⟩
  | .ifTrue h1c h1t, .ifTrue h2c h2t =>
      obtain ⟨rfl, _⟩ := evalBare_deterministic h1c h2c
      exact evalBare_deterministic h1t h2t
  | .ifTrue h1c _, .ifFalse h2c _ =>
      obtain ⟨_, hv⟩ := evalBare_deterministic h1c h2c
      cases hv
  | .ifFalse h1c _, .ifTrue h2c _ =>
      obtain ⟨_, hv⟩ := evalBare_deterministic h1c h2c
      cases hv
  | .ifFalse h1c h1e, .ifFalse h2c h2e =>
      obtain ⟨rfl, _⟩ := evalBare_deterministic h1c h2c
      exact evalBare_deterministic h1e h2e
  | .seq h1a h1b, .seq h2a h2b =>
      obtain ⟨rfl, _⟩ := evalBare_deterministic h1a h2a
      exact evalBare_deterministic h1b h2b

theorem evalBareList_deterministic {s bs s1 vs1 s2 vs2}
    (h1 : EvalBareList s bs s1 vs1) (h2 : EvalBareList s bs s2 vs2) :
    s1 = s2 ∧ vs1 = vs2 := by
  match h1, h2 with
  | .listNil, .listNil => exact ⟨rfl, rfl⟩
  | .listCons h1e h1es, .listCons h2e h2es =>
      obtain ⟨rfl, rfl⟩ := evalBare_deterministic h1e h2e
      obtain ⟨rfl, rfl⟩ := evalBareList_deterministic h1es h2es
      exact ⟨rfl, rfl⟩

end

mutual

/--
Physical Store Preservation Theorem for Erased Modes (`Spec` / `Proof`):
Any well-typed `Spec` or `Proof` expression (`μ ≠ .exec`) leaves the physical
runtime store `s` completely untouched (`s' = s`).
-/
theorem non_exec_preserves_store
    {Γ Δ G μ e mt Δ' s ρ s' ρ' v}
    (ht : HasType Γ Δ G μ e mt Δ')
    (hne : μ ≠ .exec)
    (he : EvalCore s ρ e s' ρ' v) :
    s' = s := by
  match he with
  | .unitVal => rfl
  | .boolVal => rfl
  | .intVal => rfl
  | .var =>
      cases ht with
      | varCopy => exact absurd rfl hne
      | varMove => exact absurd rfl hne
  | .ghostVar => rfl
  | .view => rfl
  | .binOp he1 he2 =>
      cases ht with
      | binOp ht1 ht2 _ =>
          have h1 := non_exec_preserves_store ht1 hne he1
          have h2 := non_exec_preserves_store ht2 hne he2
          rw [h2, h1]
  | .structLit heList =>
      cases ht with
      | structLitExec => exact absurd rfl hne
      | structLitSpec _ htList =>
          exact non_exec_list_preserves_store htList hne heList
  | .fieldProj heExpr _ =>
      cases ht with
      | fieldProjExec => exact absurd rfl hne
      | fieldProjSpec _ htExpr _ =>
          exact non_exec_preserves_store htExpr hne heExpr
  | .enumCtor heList =>
      cases ht with
      | enumCtorExec => exact absurd rfl hne
      | enumCtorSpec _ _ htList =>
          exact non_exec_list_preserves_store htList hne heList
  | .matchEnum _ _ _ _ =>
      cases ht with
      | matchEnum => exact absurd rfl hne
  | .matchSpec heScrut hArm _ heBody =>
      cases ht with
      | matchSpec _ htScrut htArms =>
          have h1 := non_exec_preserves_store htScrut hne heScrut
          obtain ⟨_, _, _, htBody⟩ := hasTypeSpecArms_lookup htArms hArm
          have h2 := non_exec_preserves_store htBody hne heBody
          rw [h2, h1]
  | .letExec _ _ =>
      cases ht with
      | letExec => exact absurd rfl hne
  | .letGhost he1 he2 =>
      cases ht with
      | letGhost ht1 ht2 =>
          have h1 := non_exec_preserves_store ht1 (by decide) he1
          have h2 := non_exec_preserves_store ht2 hne he2
          rw [h2, h1]
  | .assign _ =>
      cases ht with
      | assign => exact absurd rfl hne
  | .borrowShared _ =>
      cases ht with
      | borrowShared => exact absurd rfl hne
  | .borrowMut _ =>
      cases ht with
      | borrowMut => exact absurd rfl hne
  | .ifTrue hec het =>
      cases ht with
      | ifExpr htc htt _ =>
          have hc := non_exec_preserves_store htc hne hec
          have ht' := non_exec_preserves_store htt hne het
          rw [ht', hc]
  | .ifFalse hec hee =>
      cases ht with
      | ifExpr htc _ hte =>
          have hc := non_exec_preserves_store htc hne hec
          have he' := non_exec_preserves_store hte hne hee
          rw [he', hc]
  | .assertStmt hep hen =>
      cases ht with
      | assertStmt htp htn =>
          have h1 := non_exec_preserves_store htp (by decide) hep
          have h2 := non_exec_preserves_store htn hne hen
          rw [h2, h1]
  | .proofBlock hep hen =>
      cases ht with
      | proofBlock htp htn =>
          have h1 := non_exec_preserves_store htp (by decide) hep
          have h2 := non_exec_preserves_store htn hne hen
          rw [h2, h1]
  | .seq he1 he2 =>
      cases ht with
      | seq ht1 ht2 =>
          have h1 := non_exec_preserves_store ht1 hne he1
          have h2 := non_exec_preserves_store ht2 hne he2
          rw [h2, h1]

theorem non_exec_list_preserves_store
    {Γ Δ G μ es mts Δ' s ρ s' ρ' vs}
    (ht : HasTypeList Γ Δ G μ es mts Δ')
    (hne : μ ≠ .exec)
    (he : EvalCoreList s ρ es s' ρ' vs) :
    s' = s := by
  match he with
  | .listNil => rfl
  | .listCons he1 he2 =>
      cases ht with
      | fieldsCons ht1 ht2 =>
          have h1 := non_exec_preserves_store ht1 hne he1
          have h2 := non_exec_list_preserves_store ht2 hne he2
          rw [h2, h1]

end

mutual

/--
Forward Proof Erasure Soundness Theorem:
Every well-typed `Exec` program that evaluates in the instrumented Core semantics
evaluates to the exact same final physical store `s'` and return value `v` after
stripping all ghost bindings, assertions, and proofs via `erase`.
-/
theorem evalCore_implies_evalBare
    {Γ Δ G e mt Δ' s ρ s' ρ' v}
    (ht : HasType Γ Δ G .exec e mt Δ')
    (he : EvalCore s ρ e s' ρ' v) :
    EvalBare s (erase e) s' v := by
  match he with
  | .unitVal => exact .unitVal
  | .boolVal => exact .boolVal
  | .intVal => exact .intVal
  | .var => exact .var
  | .ghostVar => exact absurd ht exec_no_ghost_var
  | .view => exact absurd ht exec_no_view
  | .binOp he1 he2 =>
      cases ht with
      | binOp ht1 ht2 _ =>
          exact .binOp (evalCore_implies_evalBare ht1 he1) (evalCore_implies_evalBare ht2 he2)
  | .structLit heList =>
      cases ht with
      | structLitExec htList =>
          exact .structLit (evalCoreList_implies_evalBareList htList heList)
      | structLitSpec hne _ => exact absurd rfl hne
  | .fieldProj heExpr hidx =>
      cases ht with
      | fieldProjExec htExpr _ =>
          exact .fieldProj (evalCore_implies_evalBare htExpr heExpr) hidx
      | fieldProjSpec hne _ _ => exact absurd rfl hne
  | .enumCtor heList =>
      cases ht with
      | enumCtorExec _ htList =>
          exact .enumCtor (evalCoreList_implies_evalBareList htList heList)
      | enumCtorSpec hne _ _ => exact absurd rfl hne
  | .matchEnum heScrut hArm hLen heBody =>
      cases ht with
      | matchEnum htScrut htArms =>
          obtain ⟨_, _, _, _, htBody, _⟩ := hasTypeExecArms_lookup htArms hArm
          have hBareArm :=
            (eraseArms_getElem?_iff _ _ _ _).mpr ⟨_, hArm, rfl⟩
          exact .matchEnum (evalCore_implies_evalBare htScrut heScrut) hBareArm hLen
            (evalCore_implies_evalBare htBody heBody)
  | .matchSpec _ _ _ _ =>
      exact absurd ht exec_no_matchSpec
  | .letExec he1 he2 =>
      cases ht with
      | letExec ht1 ht2 =>
          exact .letExec (evalCore_implies_evalBare ht1 he1) (evalCore_implies_evalBare ht2 he2)
  | .letGhost he1 he2 =>
      cases ht with
      | letGhost ht1 ht2 =>
          have hs := non_exec_preserves_store ht1 (by decide) he1
          subst hs
          dsimp [erase]
          exact evalCore_implies_evalBare ht2 he2
  | .assign he1 =>
      cases ht with
      | assign _ ht1 _ =>
          exact .assign (evalCore_implies_evalBare ht1 he1)
  | .borrowShared he1 =>
      cases ht with
      | borrowShared _ _ _ ht1 =>
          exact .borrowShared (evalCore_implies_evalBare ht1 he1)
  | .borrowMut he1 =>
      cases ht with
      | borrowMut _ _ _ ht1 =>
          exact .borrowMut (evalCore_implies_evalBare ht1 he1)
  | .ifTrue hec het =>
      cases ht with
      | ifExpr htc htt _ =>
          exact .ifTrue (evalCore_implies_evalBare htc hec) (evalCore_implies_evalBare htt het)
  | .ifFalse hec hee =>
      cases ht with
      | ifExpr htc _ hte =>
          exact .ifFalse (evalCore_implies_evalBare htc hec) (evalCore_implies_evalBare hte hee)
  | .assertStmt hep hen =>
      cases ht with
      | assertStmt htp htn =>
          have hs := non_exec_preserves_store htp (by decide) hep
          subst hs
          dsimp [erase]
          exact evalCore_implies_evalBare htn hen
  | .proofBlock hep hen =>
      cases ht with
      | proofBlock htp htn =>
          have hs := non_exec_preserves_store htp (by decide) hep
          subst hs
          dsimp [erase]
          exact evalCore_implies_evalBare htn hen
  | .seq he1 he2 =>
      cases ht with
      | seq ht1 ht2 =>
          exact .seq (evalCore_implies_evalBare ht1 he1) (evalCore_implies_evalBare ht2 he2)

theorem evalCoreList_implies_evalBareList
    {Γ Δ G es mts Δ' s ρ s' ρ' vs}
    (ht : HasTypeList Γ Δ G .exec es mts Δ')
    (he : EvalCoreList s ρ es s' ρ' vs) :
    EvalBareList s (eraseList es) s' vs := by
  match he with
  | .listNil => exact .listNil
  | .listCons he1 he2 =>
      cases ht with
      | fieldsCons ht1 ht2 =>
          exact .listCons
            (evalCore_implies_evalBare ht1 he1)
            (evalCoreList_implies_evalBareList ht2 he2)

end

mutual

/--
Backward Proof Erasure Refinement Theorem:
For any well-typed, ghost-safe `Exec` program `e`, every bare-metal execution of
`erase e` lifts back to an instrumented `EvalCore` execution with the exact same
final physical store `s'` and return value `v`.
-/
theorem evalBare_implies_evalCore
    {Γ Δ G e mt Δ' s ρ s' v}
    (ht : HasType Γ Δ G .exec e mt Δ')
    (hsafe : GhostSafe e)
    (hb : EvalBare s (erase e) s' v) :
    ∃ ρ', EvalCore s ρ e s' ρ' v := by
  match hsafe with
  | .unitVal =>
      cases hb
      exact ⟨ρ, .unitVal⟩
  | .boolVal =>
      cases hb
      exact ⟨ρ, .boolVal⟩
  | .intVal =>
      cases hb
      exact ⟨ρ, .intVal⟩
  | .var =>
      cases hb
      exact ⟨ρ, .var⟩
  | .binOp hs1 hs2 =>
      cases ht with
      | binOp ht1 ht2 _ =>
          cases hb with
          | binOp hb1 hb2 =>
              obtain ⟨ρ1, he1⟩ := evalBare_implies_evalCore ht1 hs1 hb1
              obtain ⟨ρ2, he2⟩ := evalBare_implies_evalCore ht2 hs2 hb2
              exact ⟨ρ2, .binOp he1 he2⟩
  | .structLit hsList =>
      cases ht with
      | structLitExec htList =>
          cases hb with
          | structLit hbList =>
              obtain ⟨ρ1, heList⟩ := evalBareList_implies_evalCoreList htList hsList hbList
              exact ⟨ρ1, .structLit heList⟩
      | structLitSpec hne _ => exact absurd rfl hne
  | .fieldProj hsExpr =>
      cases ht with
      | fieldProjExec htExpr _ =>
          cases hb with
          | fieldProj hbExpr hidx =>
              obtain ⟨ρ1, heExpr⟩ := evalBare_implies_evalCore htExpr hsExpr hbExpr
              exact ⟨ρ1, .fieldProj heExpr hidx⟩
      | fieldProjSpec hne _ _ => exact absurd rfl hne
  | .enumCtor hsList =>
      cases ht with
      | enumCtorExec _ htList =>
          cases hb with
          | enumCtor hbList =>
              obtain ⟨ρ1, heList⟩ := evalBareList_implies_evalCoreList htList hsList hbList
              exact ⟨ρ1, .enumCtor heList⟩
      | enumCtorSpec hne _ _ => exact absurd rfl hne
  | .matchEnum hsScrut hsArms =>
      cases ht with
      | matchEnum htScrut htArms =>
          cases hb with
          | matchEnum hbScrut hBareArm hLen hbBody =>
              obtain ⟨cBody, hCoreArm, hEraseEq⟩ :=
                (eraseArms_getElem?_iff _ _ _ _).mp hBareArm
              obtain ⟨_, _, _, _, htBody, _⟩ := hasTypeExecArms_lookup htArms hCoreArm
              obtain ⟨ρ1, heScrut⟩ := evalBare_implies_evalCore htScrut hsScrut hbScrut
              subst hEraseEq
              obtain ⟨ρ2, heBody⟩ :=
                evalBare_implies_evalCore htBody (hsArms _ _ _ hCoreArm) hbBody
              exact ⟨ρ2, .matchEnum heScrut hCoreArm hLen heBody⟩
  | .letExec hs1 hs2 =>
      cases ht with
      | letExec ht1 ht2 =>
          cases hb with
          | letExec hb1 hb2 =>
              obtain ⟨ρ1, he1⟩ := evalBare_implies_evalCore ht1 hs1 hb1
              obtain ⟨ρ2, he2⟩ := evalBare_implies_evalCore ht2 hs2 hb2
              exact ⟨ρ2, .letExec he1 he2⟩
  | .letGhost hTerm hsBody =>
      cases ht with
      | letGhost htRhs htBody =>
          obtain ⟨s1, ρ1, v1, heRhs⟩ := hTerm s ρ
          have hsEq := non_exec_preserves_store htRhs (by decide) heRhs
          subst hsEq
          obtain ⟨ρ2, heBody⟩ :=
            evalBare_implies_evalCore (ρ := updateGhostStore ρ1 _ v1) htBody hsBody hb
          exact ⟨updateGhostStore ρ2 _ (ρ1 _), .letGhost heRhs heBody⟩
  | .assign hsRhs =>
      cases ht with
      | assign _ htRhs _ =>
          cases hb with
          | assign hbRhs =>
              obtain ⟨ρ1, heRhs⟩ := evalBare_implies_evalCore htRhs hsRhs hbRhs
              exact ⟨ρ1, .assign heRhs⟩
  | .borrowShared hsBody =>
      cases ht with
      | borrowShared _ _ _ htBody =>
          cases hb with
          | borrowShared hbBody =>
              obtain ⟨ρ1, heBody⟩ := evalBare_implies_evalCore htBody hsBody hbBody
              exact ⟨ρ1, .borrowShared heBody⟩
  | .borrowMut hsBody =>
      cases ht with
      | borrowMut _ _ _ htBody =>
          cases hb with
          | borrowMut hbBody =>
              obtain ⟨ρ1, heBody⟩ := evalBare_implies_evalCore htBody hsBody hbBody
              exact ⟨ρ1, .borrowMut heBody⟩
  | .ifExpr hsC hsT hsE =>
      cases ht with
      | ifExpr htC htT htE =>
          cases hb with
          | ifTrue hbC hbT =>
              obtain ⟨ρ1, heC⟩ := evalBare_implies_evalCore htC hsC hbC
              obtain ⟨ρ2, heT⟩ := evalBare_implies_evalCore htT hsT hbT
              exact ⟨ρ2, .ifTrue heC heT⟩
          | ifFalse hbC hbE =>
              obtain ⟨ρ1, heC⟩ := evalBare_implies_evalCore htC hsC hbC
              obtain ⟨ρ2, heE⟩ := evalBare_implies_evalCore htE hsE hbE
              exact ⟨ρ2, .ifFalse heC heE⟩
  | .assertStmt hValid hsNext =>
      cases ht with
      | assertStmt htPred htNext =>
          obtain ⟨s1, ρ1, hePred⟩ := hValid s ρ
          have hsEq := non_exec_preserves_store htPred (by decide) hePred
          subst hsEq
          obtain ⟨ρ2, heNext⟩ := evalBare_implies_evalCore (ρ := ρ1) htNext hsNext hb
          exact ⟨ρ2, .assertStmt hePred heNext⟩
  | .proofBlock hTerm hsNext =>
      cases ht with
      | proofBlock htProof htNext =>
          obtain ⟨s1, ρ1, vp, heProof⟩ := hTerm s ρ
          have hsEq := non_exec_preserves_store htProof (by decide) heProof
          subst hsEq
          obtain ⟨ρ2, heNext⟩ := evalBare_implies_evalCore (ρ := ρ1) htNext hsNext hb
          exact ⟨ρ2, .proofBlock heProof heNext⟩
  | .seq hs1 hs2 =>
      cases ht with
      | seq ht1 ht2 =>
          cases hb with
          | seq hb1 hb2 =>
              obtain ⟨ρ1, he1⟩ := evalBare_implies_evalCore ht1 hs1 hb1
              obtain ⟨ρ2, he2⟩ := evalBare_implies_evalCore ht2 hs2 hb2
              exact ⟨ρ2, .seq he1 he2⟩

theorem evalBareList_implies_evalCoreList
    {Γ Δ G es mts Δ' s ρ s' vs}
    (ht : HasTypeList Γ Δ G .exec es mts Δ')
    (hsafe : GhostSafeList es)
    (hb : EvalBareList s (eraseList es) s' vs) :
    ∃ ρ', EvalCoreList s ρ es s' ρ' vs := by
  match hsafe with
  | .safeNil =>
      cases hb
      exact ⟨ρ, .listNil⟩
  | .safeCons hs1 hs2 =>
      cases ht with
      | fieldsCons ht1 ht2 =>
          cases hb with
          | listCons hb1 hb2 =>
              obtain ⟨ρ1, he1⟩ := evalBare_implies_evalCore ht1 hs1 hb1
              obtain ⟨ρ2, he2⟩ := evalBareList_implies_evalCoreList ht2 hs2 hb2
              exact ⟨ρ2, .listCons he1 he2⟩

end

/--
Full Proof Erasure Bisimulation Theorem:
For every well-typed, ghost-safe `Exec` program `e`, instrumented Core execution and
bare-metal erased execution induce the exact same physical state transition and return value.
-/
theorem erasure_bisimulation
    {Γ Δ G e mt Δ' s ρ s' v}
    (ht : HasType Γ Δ G .exec e mt Δ')
    (hsafe : GhostSafe e) :
    (∃ ρ', EvalCore s ρ e s' ρ' v) ↔ EvalBare s (erase e) s' v := by
  constructor
  · rintro ⟨ρ', he⟩
    exact evalCore_implies_evalBare ht he
  · intro hb
    exact evalBare_implies_evalCore ht hsafe hb

/--
Ghost Non-Interference Theorem:
For any well-typed `Exec` program `e`, running `e` from the same physical store `s`
under two arbitrary ghost stores `ρ₁` and `ρ₂` always yields the exact same final
physical store and return value (`s₁ = s₂ ∧ v₁ = v₂`).
-/
theorem ghost_non_interference
    {Γ Δ G e mt Δ' s ρ1 ρ2 s1 ρ1' v1 s2 ρ2' v2}
    (ht : HasType Γ Δ G .exec e mt Δ')
    (he1 : EvalCore s ρ1 e s1 ρ1' v1)
    (he2 : EvalCore s ρ2 e s2 ρ2' v2) :
    s1 = s2 ∧ v1 = v2 := by
  have hb1 := evalCore_implies_evalBare ht he1
  have hb2 := evalCore_implies_evalBare ht he2
  exact evalBare_deterministic hb1 hb2

end Sigillum
