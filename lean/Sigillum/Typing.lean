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

/--
Modal & affine static well-formedness judgment `HasType Γ Δ G μ e Δ'`.

Encodes the core affine ownership rules and the non-interference invariants:
- `(NI-Var)`: `ghostVar` and `view` (`@`) are forbidden in `Mode.exec`.
- `(NI-Ctrl)`: `ifExpr` in `Mode.exec` requires `cond` to be typed in `Mode.exec`.
- `(NI-Frame)`: `Mode.spec` and `Mode.proof` never mutate `Δ` (`Δ' = Δ`).
- `(NI-View-Canonical)`: `view x` (`x@`) is blocked when `x` is `moved` or `mutLoan`.
-/
inductive HasType : ExecEnv → PermEnv → GhostEnv → Mode → CoreExpr → PermEnv → Prop where
  | unitVal {Γ Δ G μ} :
      HasType Γ Δ G μ .unitVal Δ

  | boolVal {Γ Δ G μ b} :
      HasType Γ Δ G μ (.boolVal b) Δ

  | intVal {Γ Δ G μ v} :
      HasType Γ Δ G μ (.intVal v) Δ

  /-- Reading a `Copy` variable in `Exec` preserves its permission. -/
  | varCopy {Γ Δ G x ty} :
      Γ x = some ty →
      ty.isCopy = true →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasType Γ Δ G .exec (.var x) Δ

  /-- Reading a `Move` variable in `Exec` requires `owned` and consumes it to `moved`. -/
  | varMove {Γ Δ G x ty} :
      Γ x = some ty →
      ty.isCopy = false →
      Δ x = .owned →
      HasType Γ Δ G .exec (.var x) (updatePerm Δ x .moved)

  /-- `(NI-Var)`: Ghost variables are only accessible outside `Mode.exec`. -/
  | ghostVar {Γ Δ G μ g s} :
      μ ≠ .exec →
      G g = some s →
      HasType Γ Δ G μ (.ghostVar g) Δ

  /-- `(NI-Var)` + `(NI-View-Canonical)`: `x@` only outside `Exec`, never when `moved` or `mutLoan`. -/
  | view {Γ Δ G μ x ty} :
      μ ≠ .exec →
      Γ x = some ty →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasType Γ Δ G μ (.view x) Δ

  | binOp {Γ Δ Δ1 Δ2 G μ op lhs rhs} :
      HasType Γ Δ G μ lhs Δ1 →
      HasType Γ Δ1 G μ rhs Δ2 →
      HasType Γ Δ G μ (.binOp op lhs rhs) Δ2

  | letExec {Γ Δ Δ1 Δ2 G x ty rhs body} :
      HasType Γ Δ G .exec rhs Δ1 →
      HasType (updateExec Γ x ty) (updatePerm Δ1 x .owned) G .exec body Δ2 →
      HasType Γ Δ G .exec (.letExec x ty rhs body) (updatePerm Δ2 x (Δ1 x))

  | letGhost {Γ Δ Δ' G μ g s rhs body} :
      HasType Γ Δ G .spec rhs Δ →
      HasType Γ Δ (updateGhost G g s) μ body Δ' →
      HasType Γ Δ G μ (.letGhost g s rhs body) Δ'

  /-- Mutation requires `Mode.exec` and exclusive `owned` permission. -/
  | assign {Γ Δ Δ1 G x ty rhs} :
      Γ x = some ty →
      HasType Γ Δ G .exec rhs Δ1 →
      Δ1 x = .owned →
      HasType Γ Δ G .exec (.assign x rhs) Δ1

  /-- Scoped shared borrow increments/tracks shared loan without mutating owner. -/
  | borrowShared {Γ Δ Δ1 G r x ty body} :
      r ≠ x →
      Γ x = some ty →
      (Δ x = .owned ∨ ∃ n, Δ x = .sharedLoan n) →
      HasType (updateExec Γ r (.ref ty))
        (updatePerm (updatePerm Δ x (.sharedLoan 1)) r .owned)
        G .exec body Δ1 →
      HasType Γ Δ G .exec (.borrowShared r x body) (updatePerm (updatePerm Δ1 r (Δ r)) x (Δ x))

  /-- Scoped mutable borrow freezes `x` as `mutLoan` and restores `x` to `owned` at `EndBorrow`. -/
  | borrowMut {Γ Δ Δ1 G m x ty body} :
      m ≠ x →
      Γ x = some ty →
      Δ x = .owned →
      HasType (updateExec Γ m (.mutRef ty))
        (updatePerm (updatePerm Δ x .mutLoan) m .owned)
        G .exec body Δ1 →
      HasType Γ Δ G .exec (.borrowMut m x body) (updatePerm (updatePerm Δ1 m (Δ m)) x .owned)

  /-- `(NI-Ctrl)`: Conditional guard is checked in the same mode `μ` (thus `Exec` guards are `Exec`). -/
  | ifExpr {Γ Δ Δ1 Δ2 G μ cond thn els} :
      HasType Γ Δ G μ cond Δ1 →
      HasType Γ Δ1 G μ thn Δ2 →
      HasType Γ Δ1 G μ els Δ2 →
      HasType Γ Δ G μ (.ifExpr cond thn els) Δ2

  | assertStmt {Γ Δ Δ' G μ pred next} :
      HasType Γ Δ G .spec pred Δ →
      HasType Γ Δ G μ next Δ' →
      HasType Γ Δ G μ (.assertStmt pred next) Δ'

  | proofBlock {Γ Δ Δ' G μ proofBody next} :
      HasType Γ Δ G .proof proofBody Δ →
      HasType Γ Δ G μ next Δ' →
      HasType Γ Δ G μ (.proofBlock proofBody next) Δ'

  | seq {Γ Δ Δ1 Δ2 G μ e1 e2} :
      HasType Γ Δ G μ e1 Δ1 →
      HasType Γ Δ1 G μ e2 Δ2 →
      HasType Γ Δ G μ (.seq e1 e2) Δ2

/-- `(NI-Frame)` Theorem: `Spec` and `Proof` expressions never alter affine ownership `Δ`. -/
theorem non_exec_preserves_perms
    {Γ Δ G μ e Δ'} (h : HasType Γ Δ G μ e Δ') (hne : μ ≠ .exec) :
    Δ' = Δ := by
  induction h with
  | unitVal => rfl
  | boolVal => rfl
  | intVal => rfl
  | varCopy => exact absurd rfl hne
  | varMove => exact absurd rfl hne
  | ghostVar => rfl
  | view => rfl
  | binOp _ _ ih1 ih2 =>
      have h1 := ih1 hne
      have h2 := ih2 hne
      rw [h2, h1]
  | letExec => exact absurd rfl hne
  | letGhost _ _ _ ih2 => exact ih2 hne
  | assign => exact absurd rfl hne
  | borrowShared => exact absurd rfl hne
  | borrowMut => exact absurd rfl hne
  | ifExpr _ _ _ ihc iht _ =>
      have hc := ihc hne
      have ht := iht hne
      rw [ht, hc]
  | assertStmt _ _ _ ih2 => exact ih2 hne
  | proofBlock _ _ _ ih2 => exact ih2 hne
  | seq _ _ ih1 ih2 =>
      have h1 := ih1 hne
      have h2 := ih2 hne
      rw [h2, h1]

/-- `(NI-Var)` Theorem: Runtime `Exec` code can never read a ghost variable. -/
theorem exec_no_ghost_var {Γ Δ G g Δ'} :
    ¬ HasType Γ Δ G .exec (.ghostVar g) Δ' := by
  intro h
  cases h with
  | ghostVar hne _ => exact hne rfl

/-- `(NI-Var)` Theorem: Runtime `Exec` code can never invoke logical view `@`. -/
theorem exec_no_view {Γ Δ G x Δ'} :
    ¬ HasType Γ Δ G .exec (.view x) Δ' := by
  intro h
  cases h with
  | view hne _ _ => exact hne rfl

/-- `(NI-View-Canonical)` Theorem: A variable frozen under `mutLoan` cannot be viewed via `x@`. -/
theorem mut_loan_blocks_view {Γ Δ G μ x Δ'} (hloan : Δ x = .mutLoan) :
    ¬ HasType Γ Δ G μ (.view x) Δ' := by
  intro h
  cases h with
  | view _ _ hperm =>
      rcases hperm with hown | ⟨n, hsh⟩
      · rw [hloan] at hown; cases hown
      · rw [hloan] at hsh; cases hsh

/-- Affine safety: a moved variable cannot be read in `Exec` mode (no use-after-move). -/
theorem moved_blocks_exec_var {Γ Δ G x Δ'} (hmoved : Δ x = .moved) :
    ¬ HasType Γ Δ G .exec (.var x) Δ' := by
  intro h
  cases h with
  | varCopy _ _ hperm =>
      rcases hperm with hown | ⟨n, hsh⟩
      · rw [hmoved] at hown; cases hown
      · rw [hmoved] at hsh; cases hsh
  | varMove _ _ hown =>
      rw [hmoved] at hown; cases hown

end Sigillum
