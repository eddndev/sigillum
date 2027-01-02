import Sigillum.Syntax

namespace Sigillum

/-- Typing context for physical `Exec` variables. -/
abbrev ExecEnv := VarId → Option TyExec

/-- Affine ownership and borrow permission map `Δ`. -/
abbrev PermEnv := VarId → PermState

/-- Typing context for erased `Ghost`/`Spec` variables. -/
abbrev GhostEnv := GhostVarId → Option SortSpec

def updateExec (Γ : ExecEnv) (x : VarId) (ty : TyExec) : ExecEnv :=
  fun y => if y = x then some ty else Γ y

def updatePerm (Δ : PermEnv) (x : VarId) (p : PermState) : PermEnv :=
  fun y => if y = x then p else Δ y

def updateGhost (G : GhostEnv) (g : GhostVarId) (s : SortSpec) : GhostEnv :=
  fun y => if y = g then some s else G y

/-- Modal classifier pairing executable machine types and erased specification sorts. -/
inductive ModalTy where
  | exec (ty : TyExec)
  | spec (sort : SortSpec)
  deriving Repr

/-- Unit classifier indexed by verification mode. -/
def unitModalTy : Mode → ModalTy
  | .exec => .exec .unit
  | .spec => .spec .unit
  | .proof => .spec .unit

/-- Boolean classifier indexed by verification mode. -/
def boolModalTy : Mode → ModalTy
  | .exec => .exec .bool
  | .spec => .spec .bool
  | .proof => .spec .bool

/-- Lift a list of executable types into modal classifiers. -/
def mapExecTys (ts : List TyExec) : List ModalTy :=
  ts.map ModalTy.exec

/-- Lift a list of specification sorts into modal classifiers. -/
def mapSpecSorts (ss : List SortSpec) : List ModalTy :=
  ss.map ModalTy.spec

/-- Bind multiple executable variables with their corresponding types left-to-right. -/
def updateExecMany (Γ : ExecEnv) : List VarId → List TyExec → ExecEnv
  | x :: xs, t :: ts => updateExecMany (updateExec Γ x t) xs ts
  | _, _ => Γ

/-- Bind multiple ghost variables with their corresponding sorts left-to-right. -/
def updateGhostMany (G : GhostEnv) : List GhostVarId → List SortSpec → GhostEnv
  | g :: gs, s :: ss => updateGhostMany (updateGhost G g s) gs ss
  | _, _ => G

/-- Mark a list of newly bound pattern variables as `owned`. -/
def bindPerms (Δ : PermEnv) : List VarId → PermEnv
  | [] => Δ
  | x :: xs => bindPerms (updatePerm Δ x .owned) xs

/-- Restore permissions of pattern-bound variables back to their outer `ΔBefore` states. -/
def restorePerms (ΔAfter ΔBefore : PermEnv) : List VarId → PermEnv
  | [] => ΔAfter
  | x :: xs => restorePerms (updatePerm ΔAfter x (ΔBefore x)) ΔBefore xs

/-- Modal typing relation for binary operators. -/
inductive BinOpTy : Mode → BinOp → ModalTy → ModalTy → ModalTy → Prop where
  | execArith {op s w} :
      (op = .add ∨ op = .sub ∨ op = .mul) →
      BinOpTy .exec op (.exec (.int s w)) (.exec (.int s w)) (.exec (.int s w))
  | execCmp {op s w} :
      (op = .eq ∨ op = .lt ∨ op = .le) →
      BinOpTy .exec op (.exec (.int s w)) (.exec (.int s w)) (.exec .bool)
  | execBoolEq :
      BinOpTy .exec .eq (.exec .bool) (.exec .bool) (.exec .bool)
  | specArith {μ op} :
      μ ≠ .exec →
      (op = .add ∨ op = .sub ∨ op = .mul) →
      BinOpTy μ op (.spec .int) (.spec .int) (.spec .int)
  | specCmp {μ op} :
      μ ≠ .exec →
      (op = .eq ∨ op = .lt ∨ op = .le) →
      BinOpTy μ op (.spec .int) (.spec .int) (.spec .bool)
  | specEq {μ s} :
      μ ≠ .exec →
      BinOpTy μ .eq (.spec s) (.spec s) (.spec .bool)

mutual

/--
Modal & affine static typing judgment `HasType Γ Δ G μ e mt Δ'`.

Encodes the core affine ownership rules, ADT typing (`struct`, `enum`, `match`),
and the non-interference invariants:
- `(NI-Var)`: `ghostVar` and `view` (`@`) are forbidden in `Mode.exec`.
- `(NI-Ctrl)`: `ifExpr` and `matchEnum` in `Mode.exec` require an `Exec` scrutinee/guard.
- `(NI-Frame)`: `Mode.spec` and `Mode.proof` never mutate `Δ` (`Δ' = Δ`).
- `(NI-View-Canonical)`: `view x` (`x@`) is blocked when `x` is `moved` or `mutLoan`.
-/
inductive HasType : ExecEnv → PermEnv → GhostEnv → Mode → CoreExpr → ModalTy → PermEnv → Prop where
  | unitVal {Γ Δ G μ} :
      HasType Γ Δ G μ .unitVal (unitModalTy μ) Δ

  | boolVal {Γ Δ G μ b} :
      HasType Γ Δ G μ (.boolVal b) (boolModalTy μ) Δ

  | intValExec {Γ Δ G s w v} :
      HasType Γ Δ G .exec (.intVal v) (.exec (.int s w)) Δ

  | intValSpec {Γ Δ G μ v} :
      μ ≠ .exec →
      HasType Γ Δ G μ (.intVal v) (.spec .int) Δ

  /-- Reading a `Copy` variable in `Exec` preserves its permission. -/
  | varCopy {Γ Δ G x ty} :
      Γ x = some ty →
      ty.isCopy = true →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasType Γ Δ G .exec (.var x) (.exec ty) Δ

  /-- Reading a `Move` variable in `Exec` requires `owned` and consumes it to `moved`. -/
  | varMove {Γ Δ G x ty} :
      Γ x = some ty →
      ty.isCopy = false →
      Δ x = .owned →
      HasType Γ Δ G .exec (.var x) (.exec ty) (updatePerm Δ x .moved)

  /-- `(NI-Var)`: Ghost variables are only accessible outside `Mode.exec`. -/
  | ghostVar {Γ Δ G μ g s} :
      μ ≠ .exec →
      G g = some s →
      HasType Γ Δ G μ (.ghostVar g) (.spec s) Δ

  /-- `(NI-Var)` + `(NI-View-Canonical)`: `x@` only outside `Exec`, never when `moved` or `mutLoan`. -/
  | view {Γ Δ G μ x ty} :
      μ ≠ .exec →
      Γ x = some ty →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasType Γ Δ G μ (.view x) (.spec ty.viewSort) Δ

  | binOp {Γ Δ Δ1 Δ2 G μ op lhs rhs mt1 mt2 mtr} :
      HasType Γ Δ G μ lhs mt1 Δ1 →
      HasType Γ Δ1 G μ rhs mt2 Δ2 →
      BinOpTy μ op mt1 mt2 mtr →
      HasType Γ Δ G μ (.binOp op lhs rhs) mtr Δ2

  /-- Executable struct literal: evaluates fields left-to-right threading affine permissions. -/
  | structLitExec {Γ Δ Δ1 G copyAttr fields fieldTys} :
      HasTypeList Γ Δ G .exec fields (mapExecTys fieldTys) Δ1 →
      HasType Γ Δ G .exec (.structLit fields) (.exec (.structTy copyAttr fieldTys)) Δ1

  /-- Specification/proof record literal: pure and permission-preserving. -/
  | structLitSpec {Γ Δ G μ fields fieldSorts} :
      μ ≠ .exec →
      HasTypeList Γ Δ G μ fields (mapSpecSorts fieldSorts) Δ →
      HasType Γ Δ G μ (.structLit fields) (.spec (.record fieldSorts)) Δ

  /-- Executable field projection on a struct expression. -/
  | fieldProjExec {Γ Δ Δ1 G expr copyAttr fieldTys idx fieldTy} :
      HasType Γ Δ G .exec expr (.exec (.structTy copyAttr fieldTys)) Δ1 →
      fieldTys[idx]? = some fieldTy →
      HasType Γ Δ G .exec (.fieldProj expr idx) (.exec fieldTy) Δ1

  /-- Specification/proof field projection on a logical record expression. -/
  | fieldProjSpec {Γ Δ G μ expr fieldSorts idx fieldSort} :
      μ ≠ .exec →
      HasType Γ Δ G μ expr (.spec (.record fieldSorts)) Δ →
      fieldSorts[idx]? = some fieldSort →
      HasType Γ Δ G μ (.fieldProj expr idx) (.spec fieldSort) Δ

  /-- Executable enum constructor: tag indexes a declared variant with matching payload types. -/
  | enumCtorExec {Γ Δ Δ1 G copyAttr variants tag payload payloadTys} :
      variants[tag]? = some payloadTys →
      HasTypeList Γ Δ G .exec payload (mapExecTys payloadTys) Δ1 →
      HasType Γ Δ G .exec (.enumCtor tag payload) (.exec (.enumTy copyAttr variants)) Δ1

  /-- Specification/proof sum constructor. -/
  | enumCtorSpec {Γ Δ G μ variants tag payload payloadSorts} :
      μ ≠ .exec →
      variants[tag]? = some payloadSorts →
      HasTypeList Γ Δ G μ payload (mapSpecSorts payloadSorts) Δ →
      HasType Γ Δ G μ (.enumCtor tag payload) (.spec (.sum variants)) Δ

  /-- `(NI-Ctrl-ADT)`: Executable exhaustive `match` requires an `Exec` enum scrutinee. -/
  | matchEnum {Γ Δ Δ1 Δ2 G scrut copyAttr variants arms resTy} :
      HasType Γ Δ G .exec scrut (.exec (.enumTy copyAttr variants)) Δ1 →
      HasTypeExecArms Γ Δ1 G variants arms resTy Δ2 →
      HasType Γ Δ G .exec (.matchEnum scrut arms) (.exec resTy) Δ2

  /-- Specification/proof exhaustive `match` on a logical sum scrutinee (`μ ≠ .exec`). -/
  | matchSpec {Γ Δ G μ scrut variants arms resSort} :
      μ ≠ .exec →
      HasType Γ Δ G μ scrut (.spec (.sum variants)) Δ →
      HasTypeSpecArms Γ Δ G μ variants arms resSort →
      HasType Γ Δ G μ (.matchSpec scrut arms) (.spec resSort) Δ

  | letExec {Γ Δ Δ1 Δ2 G x ty rhs body resTy} :
      HasType Γ Δ G .exec rhs (.exec ty) Δ1 →
      HasType (updateExec Γ x ty) (updatePerm Δ1 x .owned) G .exec body (.exec resTy) Δ2 →
      HasType Γ Δ G .exec (.letExec x ty rhs body) (.exec resTy) (updatePerm Δ2 x (Δ1 x))

  | letGhost {Γ Δ Δ' G μ g s rhs body mt} :
      HasType Γ Δ G .spec rhs (.spec s) Δ →
      HasType Γ Δ (updateGhost G g s) μ body mt Δ' →
      HasType Γ Δ G μ (.letGhost g s rhs body) mt Δ'

  /-- Mutation requires `Mode.exec` and exclusive `owned` permission. -/
  | assign {Γ Δ Δ1 G x ty rhs} :
      Γ x = some ty →
      HasType Γ Δ G .exec rhs (.exec ty) Δ1 →
      Δ1 x = .owned →
      HasType Γ Δ G .exec (.assign x rhs) (.exec .unit) Δ1

  /-- Scoped shared borrow increments/tracks shared loan without mutating owner. -/
  | borrowShared {Γ Δ Δ1 G r x ty body resTy} :
      r ≠ x →
      Γ x = some ty →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasType (updateExec Γ r (.ref ty))
        (updatePerm (updatePerm Δ x (.sharedLoan 1)) r .owned)
        G .exec body (.exec resTy) Δ1 →
      HasType Γ Δ G .exec (.borrowShared r x body) (.exec resTy)
        (updatePerm (updatePerm Δ1 r (Δ r)) x (Δ x))

  /-- Scoped mutable borrow freezes `x` as `mutLoan` and restores `x` to `owned` at `EndBorrow`. -/
  | borrowMut {Γ Δ Δ1 G m x ty body resTy} :
      m ≠ x →
      Γ x = some ty →
      Δ x = .owned →
      HasType (updateExec Γ m (.mutRef ty))
        (updatePerm (updatePerm Δ x .mutLoan) m .owned)
        G .exec body (.exec resTy) Δ1 →
      HasType Γ Δ G .exec (.borrowMut m x body) (.exec resTy)
        (updatePerm (updatePerm Δ1 m (Δ m)) x .owned)

  /-- `(NI-Ctrl)`: Conditional guard is checked in the same mode `μ` (thus `Exec` guards are `Exec`). -/
  | ifExpr {Γ Δ Δ1 Δ2 G μ cond thn els mt} :
      HasType Γ Δ G μ cond (boolModalTy μ) Δ1 →
      HasType Γ Δ1 G μ thn mt Δ2 →
      HasType Γ Δ1 G μ els mt Δ2 →
      HasType Γ Δ G μ (.ifExpr cond thn els) mt Δ2

  | assertStmt {Γ Δ Δ' G μ pred next mt} :
      HasType Γ Δ G .spec pred (.spec .bool) Δ →
      HasType Γ Δ G μ next mt Δ' →
      HasType Γ Δ G μ (.assertStmt pred next) mt Δ'

  | proofBlock {Γ Δ Δ' G μ proofBody next mt pt} :
      HasType Γ Δ G .proof proofBody pt Δ →
      HasType Γ Δ G μ next mt Δ' →
      HasType Γ Δ G μ (.proofBlock proofBody next) mt Δ'

  | seq {Γ Δ Δ1 Δ2 G μ e1 e2 mt1 mt2} :
      HasType Γ Δ G μ e1 mt1 Δ1 →
      HasType Γ Δ1 G μ e2 mt2 Δ2 →
      HasType Γ Δ G μ (.seq e1 e2) mt2 Δ2

/-- Left-to-right typing judgment for struct field and enum payload expression lists. -/
inductive HasTypeList : ExecEnv → PermEnv → GhostEnv → Mode → List CoreExpr → List ModalTy → PermEnv → Prop where
  | fieldsNil {Γ Δ G μ} :
      HasTypeList Γ Δ G μ [] [] Δ
  | fieldsCons {Γ Δ Δ1 Δ2 G μ e es mt mts} :
      HasType Γ Δ G μ e mt Δ1 →
      HasTypeList Γ Δ1 G μ es mts Δ2 →
      HasTypeList Γ Δ G μ (e :: es) (mt :: mts) Δ2

/-- Exhaustive executable match-arm typing with uniform post-match permission join `Δ2`. -/
inductive HasTypeExecArms :
    ExecEnv → PermEnv → GhostEnv → List (List TyExec) → List CoreArm → TyExec → PermEnv → Prop where
  | execArmsEmpty {Γ Δ G resTy} :
      HasTypeExecArms Γ Δ G [] [] resTy Δ
  | execArmsOne {Γ Δ Δ' G payloadTys binders body resTy} :
      binders.length = payloadTys.length →
      HasType (updateExecMany Γ binders payloadTys) (bindPerms Δ binders) G .exec body (.exec resTy) Δ' →
      HasTypeExecArms Γ Δ G [payloadTys] [.mk binders body] resTy (restorePerms Δ' Δ binders)
  | execArmsCons {Γ Δ Δ' Δ2 G payloadTys restVs binders body restArms resTy} :
      binders.length = payloadTys.length →
      HasType (updateExecMany Γ binders payloadTys) (bindPerms Δ binders) G .exec body (.exec resTy) Δ' →
      restorePerms Δ' Δ binders = Δ2 →
      HasTypeExecArms Γ Δ G restVs restArms resTy Δ2 →
      HasTypeExecArms Γ Δ G (payloadTys :: restVs) (.mk binders body :: restArms) resTy Δ2

/-- Exhaustive specification/proof match-arm typing binding ghost payload variables. -/
inductive HasTypeSpecArms :
    ExecEnv → PermEnv → GhostEnv → Mode → List (List SortSpec) → List SpecArm → SortSpec → Prop where
  | specArmsNil {Γ Δ G μ resSort} :
      μ ≠ .exec →
      HasTypeSpecArms Γ Δ G μ [] [] resSort
  | specArmsCons {Γ Δ G μ payloadSorts restVs binders body restArms resSort} :
      μ ≠ .exec →
      binders.length = payloadSorts.length →
      HasType Γ Δ (updateGhostMany G binders payloadSorts) μ body (.spec resSort) Δ →
      HasTypeSpecArms Γ Δ G μ restVs restArms resSort →
      HasTypeSpecArms Γ Δ G μ (payloadSorts :: restVs) (.mk binders body :: restArms) resSort

end

/-- Erased binary operator typing relation for `BareExpr`. -/
inductive BareBinOpTy : BinOp → TyExec → TyExec → TyExec → Prop where
  | arith {op s w} :
      (op = .add ∨ op = .sub ∨ op = .mul) →
      BareBinOpTy op (.int s w) (.int s w) (.int s w)
  | cmp {op s w} :
      (op = .eq ∨ op = .lt ∨ op = .le) →
      BareBinOpTy op (.int s w) (.int s w) .bool
  | boolEq :
      BareBinOpTy .eq .bool .bool .bool

mutual

/-- Bare-metal erased affine typing judgment `HasTypeBare Γ Δ b ty Δ'`. -/
inductive HasTypeBare : ExecEnv → PermEnv → BareExpr → TyExec → PermEnv → Prop where
  | bareUnitVal {Γ Δ} :
      HasTypeBare Γ Δ .unitVal .unit Δ

  | bareBoolVal {Γ Δ b} :
      HasTypeBare Γ Δ (.boolVal b) .bool Δ

  | bareIntVal {Γ Δ s w v} :
      HasTypeBare Γ Δ (.intVal v) (.int s w) Δ

  | bareVarCopy {Γ Δ x ty} :
      Γ x = some ty →
      ty.isCopy = true →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasTypeBare Γ Δ (.var x) ty Δ

  | bareVarMove {Γ Δ x ty} :
      Γ x = some ty →
      ty.isCopy = false →
      Δ x = .owned →
      HasTypeBare Γ Δ (.var x) ty (updatePerm Δ x .moved)

  | bareBinOp {Γ Δ Δ1 Δ2 op lhs rhs t1 t2 tr} :
      HasTypeBare Γ Δ lhs t1 Δ1 →
      HasTypeBare Γ Δ1 rhs t2 Δ2 →
      BareBinOpTy op t1 t2 tr →
      HasTypeBare Γ Δ (.binOp op lhs rhs) tr Δ2

  | bareStructLit {Γ Δ Δ1 copyAttr fields fieldTys} :
      HasTypeBareList Γ Δ fields fieldTys Δ1 →
      HasTypeBare Γ Δ (.structLit fields) (.structTy copyAttr fieldTys) Δ1

  | bareFieldProj {Γ Δ Δ1 expr copyAttr fieldTys idx fieldTy} :
      HasTypeBare Γ Δ expr (.structTy copyAttr fieldTys) Δ1 →
      fieldTys[idx]? = some fieldTy →
      HasTypeBare Γ Δ (.fieldProj expr idx) fieldTy Δ1

  | bareEnumCtor {Γ Δ Δ1 copyAttr variants tag payload payloadTys} :
      variants[tag]? = some payloadTys →
      HasTypeBareList Γ Δ payload payloadTys Δ1 →
      HasTypeBare Γ Δ (.enumCtor tag payload) (.enumTy copyAttr variants) Δ1

  | bareMatchEnum {Γ Δ Δ1 Δ2 scrut copyAttr variants arms resTy} :
      HasTypeBare Γ Δ scrut (.enumTy copyAttr variants) Δ1 →
      HasTypeBareArms Γ Δ1 variants arms resTy Δ2 →
      HasTypeBare Γ Δ (.matchEnum scrut arms) resTy Δ2

  | bareLetExec {Γ Δ Δ1 Δ2 x ty rhs body resTy} :
      HasTypeBare Γ Δ rhs ty Δ1 →
      HasTypeBare (updateExec Γ x ty) (updatePerm Δ1 x .owned) body resTy Δ2 →
      HasTypeBare Γ Δ (.letExec x rhs body) resTy (updatePerm Δ2 x (Δ1 x))

  | bareAssign {Γ Δ Δ1 x ty rhs} :
      Γ x = some ty →
      HasTypeBare Γ Δ rhs ty Δ1 →
      Δ1 x = .owned →
      HasTypeBare Γ Δ (.assign x rhs) .unit Δ1

  | bareBorrowShared {Γ Δ Δ1 r x ty body resTy} :
      r ≠ x →
      Γ x = some ty →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasTypeBare (updateExec Γ r (.ref ty))
        (updatePerm (updatePerm Δ x (.sharedLoan 1)) r .owned)
        body resTy Δ1 →
      HasTypeBare Γ Δ (.borrowShared r x body) resTy
        (updatePerm (updatePerm Δ1 r (Δ r)) x (Δ x))

  | bareBorrowMut {Γ Δ Δ1 m x ty body resTy} :
      m ≠ x →
      Γ x = some ty →
      Δ x = .owned →
      HasTypeBare (updateExec Γ m (.mutRef ty))
        (updatePerm (updatePerm Δ x .mutLoan) m .owned)
        body resTy Δ1 →
      HasTypeBare Γ Δ (.borrowMut m x body) resTy
        (updatePerm (updatePerm Δ1 m (Δ m)) x .owned)

  | bareIfExpr {Γ Δ Δ1 Δ2 cond thn els ty} :
      HasTypeBare Γ Δ cond .bool Δ1 →
      HasTypeBare Γ Δ1 thn ty Δ2 →
      HasTypeBare Γ Δ1 els ty Δ2 →
      HasTypeBare Γ Δ (.ifExpr cond thn els) ty Δ2

  | bareSeq {Γ Δ Δ1 Δ2 e1 e2 t1 t2} :
      HasTypeBare Γ Δ e1 t1 Δ1 →
      HasTypeBare Γ Δ1 e2 t2 Δ2 →
      HasTypeBare Γ Δ (.seq e1 e2) t2 Δ2

/-- Left-to-right bare-metal typing for struct fields and enum payloads. -/
inductive HasTypeBareList : ExecEnv → PermEnv → List BareExpr → List TyExec → PermEnv → Prop where
  | bareFieldsNil {Γ Δ} :
      HasTypeBareList Γ Δ [] [] Δ
  | bareFieldsCons {Γ Δ Δ1 Δ2 e es t ts} :
      HasTypeBare Γ Δ e t Δ1 →
      HasTypeBareList Γ Δ1 es ts Δ2 →
      HasTypeBareList Γ Δ (e :: es) (t :: ts) Δ2

/-- Exhaustive bare-metal match-arm typing with uniform post-match permission join `Δ2`. -/
inductive HasTypeBareArms :
    ExecEnv → PermEnv → List (List TyExec) → List BareArm → TyExec → PermEnv → Prop where
  | bareArmsEmpty {Γ Δ resTy} :
      HasTypeBareArms Γ Δ [] [] resTy Δ
  | bareArmsOne {Γ Δ Δ' payloadTys binders body resTy} :
      binders.length = payloadTys.length →
      HasTypeBare (updateExecMany Γ binders payloadTys) (bindPerms Δ binders) body resTy Δ' →
      HasTypeBareArms Γ Δ [payloadTys] [.mk binders body] resTy (restorePerms Δ' Δ binders)
  | bareArmsCons {Γ Δ Δ' Δ2 payloadTys restVs binders body restArms resTy} :
      binders.length = payloadTys.length →
      HasTypeBare (updateExecMany Γ binders payloadTys) (bindPerms Δ binders) body resTy Δ' →
      restorePerms Δ' Δ binders = Δ2 →
      HasTypeBareArms Γ Δ restVs restArms resTy Δ2 →
      HasTypeBareArms Γ Δ (payloadTys :: restVs) (.mk binders body :: restArms) resTy Δ2

end

/-- Well-typed executable match arms cover the exact number of declared enum variants. -/
theorem hasTypeExecArms_length {Γ Δ G vs arms resTy Δ2}
    (h : HasTypeExecArms Γ Δ G vs arms resTy Δ2) :
    arms.length = vs.length := by
  match h with
  | .execArmsEmpty => rfl
  | .execArmsOne _ _ => rfl
  | .execArmsCons _ _ _ htail =>
      simp [hasTypeExecArms_length htail]

/-- Looking up an executable match arm recovers its variant payload typing and permission join. -/
theorem hasTypeExecArms_lookup {Γ Δ G vs arms resTy Δ2} {tag : Nat} {binders body}
    (h : HasTypeExecArms Γ Δ G vs arms resTy Δ2)
    (ha : arms[tag]? = some (CoreArm.mk binders body)) :
    ∃ payloadTys Δ',
      vs[tag]? = some payloadTys ∧
      binders.length = payloadTys.length ∧
      HasType (updateExecMany Γ binders payloadTys) (bindPerms Δ binders) G .exec body (.exec resTy) Δ' ∧
      restorePerms Δ' Δ binders = Δ2 := by
  match h with
  | .execArmsEmpty =>
      simp at ha
  | .execArmsOne hlen hbody =>
      cases tag with
      | zero =>
          simp at ha
          rcases ha with ⟨rfl, rfl⟩
          exact ⟨_, _, rfl, hlen, hbody, rfl⟩
      | succ k =>
          simp at ha
  | .execArmsCons hlen hbody hrest htail =>
      cases tag with
      | zero =>
          simp at ha
          rcases ha with ⟨rfl, rfl⟩
          exact ⟨_, _, rfl, hlen, hbody, hrest⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact hasTypeExecArms_lookup htail ha

/-- Looking up a specification match arm recovers its ghost payload typing. -/
theorem hasTypeSpecArms_lookup {Γ Δ G μ vs arms resSort} {tag : Nat} {binders body}
    (h : HasTypeSpecArms Γ Δ G μ vs arms resSort)
    (ha : arms[tag]? = some (SpecArm.mk binders body)) :
    ∃ payloadSorts,
      vs[tag]? = some payloadSorts ∧
      binders.length = payloadSorts.length ∧
      HasType Γ Δ (updateGhostMany G binders payloadSorts) μ body (.spec resSort) Δ := by
  match h with
  | .specArmsNil _ =>
      simp at ha
  | .specArmsCons _ hlen hbody htail =>
      cases tag with
      | zero =>
          simp at ha
          rcases ha with ⟨rfl, rfl⟩
          exact ⟨_, rfl, hlen, hbody⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact hasTypeSpecArms_lookup htail ha

/-- `(NI-Frame)` Theorem: `Spec` and `Proof` expressions never alter affine ownership `Δ`. -/
theorem non_exec_preserves_perms
    {Γ Δ G μ e mt Δ'} (h : HasType Γ Δ G μ e mt Δ') (hne : μ ≠ .exec) :
    Δ' = Δ := by
  match h with
  | .unitVal => rfl
  | .boolVal => rfl
  | .intValExec => exact absurd rfl hne
  | .intValSpec _ => rfl
  | .varCopy _ _ _ => exact absurd rfl hne
  | .varMove _ _ _ => exact absurd rfl hne
  | .ghostVar _ _ => rfl
  | .view _ _ _ => rfl
  | .binOp h1 h2 _ =>
      have e1 := non_exec_preserves_perms h1 hne
      have e2 := non_exec_preserves_perms h2 hne
      rw [e2, e1]
  | .structLitExec _ => exact absurd rfl hne
  | .structLitSpec _ _ => rfl
  | .fieldProjExec _ _ => exact absurd rfl hne
  | .fieldProjSpec _ _ _ => rfl
  | .enumCtorExec _ _ => exact absurd rfl hne
  | .enumCtorSpec _ _ _ => rfl
  | .matchEnum _ _ => exact absurd rfl hne
  | .matchSpec _ _ _ => rfl
  | .letExec _ _ => exact absurd rfl hne
  | .letGhost _ hbody => exact non_exec_preserves_perms hbody hne
  | .assign _ _ _ => exact absurd rfl hne
  | .borrowShared _ _ _ _ => exact absurd rfl hne
  | .borrowMut _ _ _ _ => exact absurd rfl hne
  | .ifExpr hc ht _ =>
      have ec := non_exec_preserves_perms hc hne
      have et := non_exec_preserves_perms ht hne
      rw [et, ec]
  | .assertStmt _ hnext => exact non_exec_preserves_perms hnext hne
  | .proofBlock _ hnext => exact non_exec_preserves_perms hnext hne
  | .seq h1 h2 =>
      have e1 := non_exec_preserves_perms h1 hne
      have e2 := non_exec_preserves_perms h2 hne
      rw [e2, e1]

/-- Every well-typed `Mode.exec` expression carries an executable machine type `.exec ty`. -/
theorem exec_mode_has_exec_ty
    {Γ Δ G e mt Δ'} (h : HasType Γ Δ G .exec e mt Δ') :
    ∃ ty, mt = .exec ty := by
  generalize hm : Mode.exec = μ at h
  match h with
  | .unitVal => subst hm; exact ⟨.unit, rfl⟩
  | .boolVal => subst hm; exact ⟨.bool, rfl⟩
  | .intValExec => exact ⟨_, rfl⟩
  | .intValSpec hne => exact absurd hm.symm hne
  | .varCopy _ _ _ => exact ⟨_, rfl⟩
  | .varMove _ _ _ => exact ⟨_, rfl⟩
  | .ghostVar hne _ => exact absurd hm.symm hne
  | .view hne _ _ => exact absurd hm.symm hne
  | .binOp _ _ hbin =>
      subst hm
      cases hbin with
      | execArith _ => exact ⟨_, rfl⟩
      | execCmp _ => exact ⟨_, rfl⟩
      | execBoolEq => exact ⟨_, rfl⟩
      | specArith hne _ => exact absurd rfl hne
      | specCmp hne _ => exact absurd rfl hne
      | specEq hne => exact absurd rfl hne
  | .structLitExec _ => exact ⟨_, rfl⟩
  | .structLitSpec hne _ => exact absurd hm.symm hne
  | .fieldProjExec _ _ => exact ⟨_, rfl⟩
  | .fieldProjSpec hne _ _ => exact absurd hm.symm hne
  | .enumCtorExec _ _ => exact ⟨_, rfl⟩
  | .enumCtorSpec hne _ _ => exact absurd hm.symm hne
  | .matchEnum _ _ => exact ⟨_, rfl⟩
  | .matchSpec hne _ _ => exact absurd hm.symm hne
  | .letExec _ _ => exact ⟨_, rfl⟩
  | .letGhost _ hbody => subst hm; exact exec_mode_has_exec_ty hbody
  | .assign _ _ _ => exact ⟨_, rfl⟩
  | .borrowShared _ _ _ _ => exact ⟨_, rfl⟩
  | .borrowMut _ _ _ _ => exact ⟨_, rfl⟩
  | .ifExpr _ ht _ => subst hm; exact exec_mode_has_exec_ty ht
  | .assertStmt _ hnext => subst hm; exact exec_mode_has_exec_ty hnext
  | .proofBlock _ hnext => subst hm; exact exec_mode_has_exec_ty hnext
  | .seq _ h2 => subst hm; exact exec_mode_has_exec_ty h2

/-- `(NI-Var)` Theorem: Runtime `Exec` code can never read a ghost variable. -/
theorem exec_no_ghost_var {Γ Δ G g mt Δ'} :
    ¬ HasType Γ Δ G .exec (.ghostVar g) mt Δ' := by
  intro h
  cases h with
  | ghostVar hne _ => exact hne rfl

/-- `(NI-Var)` Theorem: Runtime `Exec` code can never invoke logical view `@`. -/
theorem exec_no_view {Γ Δ G x mt Δ'} :
    ¬ HasType Γ Δ G .exec (.view x) mt Δ' := by
  intro h
  cases h with
  | view hne _ _ => exact hne rfl

/-- `(NI-Ctrl-ADT)` Theorem: Runtime `Exec` code can never execute a specification match `matchSpec`. -/
theorem exec_no_matchSpec {Γ Δ G scrut arms mt Δ'} :
    ¬ HasType Γ Δ G .exec (.matchSpec scrut arms) mt Δ' := by
  intro h
  cases h with
  | matchSpec hne _ _ => exact hne rfl

/-- `(NI-Ctrl-ADT)` Theorem: Any executable `matchEnum` scrutinizes an `Exec` enum expression. -/
theorem exec_match_scrut_is_exec {Γ Δ G scrut arms mt Δ'}
    (h : HasType Γ Δ G .exec (.matchEnum scrut arms) mt Δ') :
    ∃ copyAttr variants Δ1, HasType Γ Δ G .exec scrut (.exec (.enumTy copyAttr variants)) Δ1 := by
  cases h with
  | matchEnum hscrut _ => exact ⟨_, _, _, hscrut⟩

/-- `(NI-View-Canonical)` Theorem: A variable frozen under `mutLoan` cannot be viewed via `x@`. -/
theorem mut_loan_blocks_view {Γ Δ G μ x mt Δ'} (hloan : Δ x = .mutLoan) :
    ¬ HasType Γ Δ G μ (.view x) mt Δ' := by
  intro h
  cases h with
  | view _ _ hperm =>
      rcases hperm with hown | ⟨n, hsh⟩
      · rw [hloan] at hown; cases hown
      · rw [hloan] at hsh; cases hsh

/-- Affine safety: a moved variable cannot be read in `Exec` mode (no use-after-move). -/
theorem moved_blocks_exec_var {Γ Δ G x mt Δ'} (hmoved : Δ x = .moved) :
    ¬ HasType Γ Δ G .exec (.var x) mt Δ' := by
  intro h
  cases h with
  | varCopy _ _ hperm =>
      rcases hperm with hown | ⟨n, hsh⟩
      · rw [hmoved] at hown; cases hown
      · rw [hmoved] at hsh; cases hsh
  | varMove _ _ hown =>
      rw [hmoved] at hown; cases hown

end Sigillum
