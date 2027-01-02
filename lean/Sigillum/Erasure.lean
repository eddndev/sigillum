import Sigillum.Typing

namespace Sigillum

/--
Syntactic proof erasure `erase : CoreExpr → BareExpr` (Section 3.4).

Strips all `Spec`, `Proof`, `ghost`, `assert`, and `@` constructs before MIR lowering.
Because `BareExpr` cannot syntactically represent ghost/proof nodes, erasure is
guaranteed by type construction.
-/
def erase : CoreExpr → BareExpr
  | .unitVal => .unitVal
  | .boolVal b => .boolVal b
  | .intVal v => .intVal v
  | .var x => .var x
  | .ghostVar _ => .unitVal
  | .view _ => .unitVal
  | .binOp op lhs rhs => .binOp op (erase lhs) (erase rhs)
  | .letExec x _ rhs body => .letExec x (erase rhs) (erase body)
  | .letGhost _ _ _ body => erase body
  | .assign x rhs => .assign x (erase rhs)
  | .borrowShared r x body => .borrowShared r x (erase body)
  | .borrowMut m x body => .borrowMut m x (erase body)
  | .ifExpr cond thn els => .ifExpr (erase cond) (erase thn) (erase els)
  | .assertStmt _ next => erase next
  | .proofBlock _ next => erase next
  | .seq e1 e2 => .seq (erase e1) (erase e2)

/-- Physical machine store (`Exec` variables -> runtime values). -/
abbrev Store := VarId → Int

/-- Erased logical ghost store (`Ghost` variables -> mathematical values). -/
abbrev GhostStore := GhostVarId → Int

def updateStore (s : Store) (x : VarId) (v : Int) : Store :=
  fun y => if y = x then v else s y

def updateGhostStore (ρ : GhostStore) (g : GhostVarId) (v : Int) : GhostStore :=
  fun y => if y = g then v else ρ y

/-- Exact binary operator evaluation (`1` = true, `0` = false for comparisons). -/
def evalBinOp (op : BinOp) (v1 v2 : Int) : Int :=
  match op with
  | .add => v1 + v2
  | .sub => v1 - v2
  | .mul => v1 * v2
  | .eq => if v1 == v2 then 1 else 0
  | .lt => if v1 < v2 then 1 else 0
  | .le => if v1 ≤ v2 then 1 else 0

/--
Instrumented big-step operational semantics `EvalCore s ρ e s' ρ' v`.
Executes both physical state `s` and ghost/assertion/proof state `ρ`.
-/
inductive EvalCore : Store → GhostStore → CoreExpr → Store → GhostStore → Int → Prop where
  | unitVal {s ρ} :
      EvalCore s ρ .unitVal s ρ 0

  | boolVal {s ρ b} :
      EvalCore s ρ (.boolVal b) s ρ (if b then 1 else 0)

  | intVal {s ρ v} :
      EvalCore s ρ (.intVal v) s ρ v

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
      EvalCore s ρ (.assign x rhs) (updateStore s1 x v) ρ1 0

  | borrowShared {s ρ s1 ρ1 r x body v} :
      EvalCore (updateStore s r (s x)) ρ body s1 ρ1 v →
      EvalCore s ρ (.borrowShared r x body) (updateStore s1 r (s r)) ρ1 v

  /-- Functional Loan-Restore: mutating `m` updates `m`, and `EndBorrow` restores `x := s1 m`. -/
  | borrowMut {s ρ s1 ρ1 m x body v} :
      EvalCore (updateStore s m (s x)) ρ body s1 ρ1 v →
      EvalCore s ρ (.borrowMut m x body)
        (updateStore (updateStore s1 m (s m)) x (s1 m)) ρ1 v

  | ifTrue {s ρ s1 ρ1 s2 ρ2 cond thn els vc vt} :
      EvalCore s ρ cond s1 ρ1 vc →
      vc ≠ 0 →
      EvalCore s1 ρ1 thn s2 ρ2 vt →
      EvalCore s ρ (.ifExpr cond thn els) s2 ρ2 vt

  | ifFalse {s ρ s1 ρ1 s2 ρ2 cond thn els ve} :
      EvalCore s ρ cond s1 ρ1 0 →
      EvalCore s1 ρ1 els s2 ρ2 ve →
      EvalCore s ρ (.ifExpr cond thn els) s2 ρ2 ve

  | assertStmt {s ρ s1 ρ1 s2 ρ2 pred next vp v} :
      EvalCore s ρ pred s1 ρ1 vp →
      vp ≠ 0 →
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

/--
Bare-metal big-step operational semantics `EvalBare s b s' v`.
Operates exclusively on physical store `s` with zero ghost state and zero runtime checks.
-/
inductive EvalBare : Store → BareExpr → Store → Int → Prop where
  | unitVal {s} :
      EvalBare s .unitVal s 0

  | boolVal {s b} :
      EvalBare s (.boolVal b) s (if b then 1 else 0)

  | intVal {s v} :
      EvalBare s (.intVal v) s v

  | var {s x} :
      EvalBare s (.var x) s (s x)

  | binOp {s s1 s2 op lhs rhs v1 v2} :
      EvalBare s lhs s1 v1 →
      EvalBare s1 rhs s2 v2 →
      EvalBare s (.binOp op lhs rhs) s2 (evalBinOp op v1 v2)

  | letExec {s s1 s2 x rhs body v1 v2} :
      EvalBare s rhs s1 v1 →
      EvalBare (updateStore s1 x v1) body s2 v2 →
      EvalBare s (.letExec x rhs body) (updateStore s2 x (s1 x)) v2

  | assign {s s1 x rhs v} :
      EvalBare s rhs s1 v →
      EvalBare s (.assign x rhs) (updateStore s1 x v) 0

  | borrowShared {s s1 r x body v} :
      EvalBare (updateStore s r (s x)) body s1 v →
      EvalBare s (.borrowShared r x body) (updateStore s1 r (s r)) v

  | borrowMut {s s1 m x body v} :
      EvalBare (updateStore s m (s x)) body s1 v →
      EvalBare s (.borrowMut m x body)
        (updateStore (updateStore s1 m (s m)) x (s1 m)) v

  | ifTrue {s s1 s2 cond thn els vc vt} :
      EvalBare s cond s1 vc →
      vc ≠ 0 →
      EvalBare s1 thn s2 vt →
      EvalBare s (.ifExpr cond thn els) s2 vt

  | ifFalse {s s1 s2 cond thn els ve} :
      EvalBare s cond s1 0 →
      EvalBare s1 els s2 ve →
      EvalBare s (.ifExpr cond thn els) s2 ve

  | seq {s s1 s2 e1 e2 v1 v2} :
      EvalBare s e1 s1 v1 →
      EvalBare s1 e2 s2 v2 →
      EvalBare s (.seq e1 e2) s2 v2

/-- Bare-metal erased execution is completely deterministic. -/
theorem evalBare_deterministic {s b s1 v1 s2 v2}
    (h1 : EvalBare s b s1 v1) (h2 : EvalBare s b s2 v2) :
    s1 = s2 ∧ v1 = v2 := by
  induction h1 generalizing s2 v2 with
  | unitVal => cases h2; exact ⟨rfl, rfl⟩
  | boolVal => cases h2; exact ⟨rfl, rfl⟩
  | intVal => cases h2; exact ⟨rfl, rfl⟩
  | var => cases h2; exact ⟨rfl, rfl⟩
  | binOp _ _ ih1 ih2 =>
      cases h2 with
      | binOp h2l h2r =>
          obtain ⟨rfl, rfl⟩ := ih1 h2l
          obtain ⟨rfl, rfl⟩ := ih2 h2r
          exact ⟨rfl, rfl⟩
  | letExec _ _ ih1 ih2 =>
      cases h2 with
      | letExec h2r h2b =>
          obtain ⟨rfl, rfl⟩ := ih1 h2r
          obtain ⟨rfl, rfl⟩ := ih2 h2b
          exact ⟨rfl, rfl⟩
  | assign _ ih =>
      cases h2 with
      | assign h2r =>
          obtain ⟨rfl, rfl⟩ := ih h2r
          exact ⟨rfl, rfl⟩
  | borrowShared _ ih =>
      cases h2 with
      | borrowShared h2b =>
          obtain ⟨rfl, rfl⟩ := ih h2b
          exact ⟨rfl, rfl⟩
  | borrowMut _ ih =>
      cases h2 with
      | borrowMut h2b =>
          obtain ⟨rfl, rfl⟩ := ih h2b
          exact ⟨rfl, rfl⟩
  | ifTrue _ hne _ ihc iht =>
      cases h2 with
      | ifTrue h2c _ h2t =>
          obtain ⟨rfl, rfl⟩ := ihc h2c
          exact iht h2t
      | ifFalse h2c _ =>
          obtain ⟨_, hv⟩ := ihc h2c
          exact absurd hv hne
  | ifFalse _ _ ihc ihe =>
      cases h2 with
      | ifTrue h2c hne _ =>
          obtain ⟨_, hv⟩ := ihc h2c
          exact absurd hv.symm hne
      | ifFalse h2c h2e =>
          obtain ⟨rfl, _⟩ := ihc h2c
          exact ihe h2e
  | seq _ _ ih1 ih2 =>
      cases h2 with
      | seq h2a h2b =>
          obtain ⟨rfl, _⟩ := ih1 h2a
          exact ih2 h2b

/--
Physical Store Preservation Theorem for Erased Modes (`Spec` / `Proof`):
Any well-typed `Spec` or `Proof` expression (`μ ≠ .exec`) leaves the physical
runtime store `s` completely untouched (`s' = s`).
-/
theorem non_exec_preserves_store
    {Γ Δ G μ e Δ' s ρ s' ρ' v}
    (ht : HasType Γ Δ G μ e Δ')
    (hne : μ ≠ .exec)
    (he : EvalCore s ρ e s' ρ' v) :
    s' = s := by
  induction he generalizing Γ Δ G μ Δ' with
  | unitVal => rfl
  | boolVal => rfl
  | intVal => rfl
  | var =>
      cases ht with
      | varCopy => exact absurd rfl hne
      | varMove => exact absurd rfl hne
  | ghostVar => rfl
  | view => rfl
  | binOp _ _ ih1 ih2 =>
      cases ht with
      | binOp htl htr =>
          have h1 := ih1 htl hne
          have h2 := ih2 htr hne
          rw [h2, h1]
  | letExec =>
      cases ht with
      | letExec => exact absurd rfl hne
  | letGhost _ _ ih1 ih2 =>
      cases ht with
      | letGhost htr htb =>
          have h1 := ih1 htr (by decide)
          have h2 := ih2 htb hne
          rw [h2, h1]
  | assign =>
      cases ht with
      | assign => exact absurd rfl hne
  | borrowShared =>
      cases ht with
      | borrowShared => exact absurd rfl hne
  | borrowMut =>
      cases ht with
      | borrowMut => exact absurd rfl hne
  | ifTrue _ _ _ ihc iht =>
      cases ht with
      | ifExpr htc htt _ =>
          have hc := ihc htc hne
          have ht' := iht htt hne
          rw [ht', hc]
  | ifFalse _ _ ihc ihe =>
      cases ht with
      | ifExpr htc _ hte =>
          have hc := ihc htc hne
          have he' := ihe hte hne
          rw [he', hc]
  | assertStmt _ _ _ ih1 ih2 =>
      cases ht with
      | assertStmt htp htn =>
          have h1 := ih1 htp (by decide)
          have h2 := ih2 htn hne
          rw [h2, h1]
  | proofBlock _ _ ih1 ih2 =>
      cases ht with
      | proofBlock htp htn =>
          have h1 := ih1 htp (by decide)
          have h2 := ih2 htn hne
          rw [h2, h1]
  | seq _ _ ih1 ih2 =>
      cases ht with
      | seq ht1 ht2 =>
          have h1 := ih1 ht1 hne
          have h2 := ih2 ht2 hne
          rw [h2, h1]

/--
Forward Proof Erasure Soundness Theorem:
Every well-typed `Exec` program that evaluates in the instrumented Core semantics
evaluates to the **exact same final physical store `s'` and return value `v`** after
stripping all ghost bindings, assertions, and proofs via `erase`.
-/
theorem evalCore_implies_evalBare
    {Γ Δ G e Δ' s ρ s' ρ' v}
    (ht : HasType Γ Δ G .exec e Δ')
    (he : EvalCore s ρ e s' ρ' v) :
    EvalBare s (erase e) s' v := by
  induction he generalizing Γ Δ G Δ' with
  | unitVal => exact .unitVal
  | boolVal => exact .boolVal
  | intVal => exact .intVal
  | var => exact .var
  | ghostVar => exact absurd ht exec_no_ghost_var
  | view => exact absurd ht exec_no_view
  | binOp _ _ ih1 ih2 =>
      cases ht with
      | binOp htl htr =>
          exact .binOp (ih1 htl) (ih2 htr)
  | letExec _ _ ih1 ih2 =>
      cases ht with
      | letExec htr htb =>
          exact .letExec (ih1 htr) (ih2 htb)
  | letGhost h1 _ _ ih2 =>
      cases ht with
      | letGhost htr htb =>
          have hs := non_exec_preserves_store htr (by decide) h1
          subst hs
          exact ih2 htb
  | assign _ ih =>
      cases ht with
      | assign _ htr _ =>
          exact .assign (ih htr)
  | borrowShared _ ih =>
      cases ht with
      | borrowShared _ _ _ htb =>
          exact .borrowShared (ih htb)
  | borrowMut _ ih =>
      cases ht with
      | borrowMut _ _ _ htb =>
          exact .borrowMut (ih htb)
  | ifTrue _ hne _ ihc iht =>
      cases ht with
      | ifExpr htc htt _ =>
          exact .ifTrue (ihc htc) hne (iht htt)
  | ifFalse _ _ ihc ihe =>
      cases ht with
      | ifExpr htc _ hte =>
          exact .ifFalse (ihc htc) (ihe hte)
  | assertStmt h1 _ _ _ ih2 =>
      cases ht with
      | assertStmt htp htn =>
          have hs := non_exec_preserves_store htp (by decide) h1
          subst hs
          exact ih2 htn
  | proofBlock h1 _ _ ih2 =>
      cases ht with
      | proofBlock htp htn =>
          have hs := non_exec_preserves_store htp (by decide) h1
          subst hs
          exact ih2 htn
  | seq _ _ ih1 ih2 =>
      cases ht with
      | seq ht1 ht2 =>
          exact .seq (ih1 ht1) (ih2 ht2)

/--
Ghost Non-Interference Theorem:
For any well-typed `Exec` program `e`, running `e` from the same physical store `s`
under two arbitrary ghost stores `ρ₁` and `ρ₂` always yields the exact same final
physical store and return value (`s₁ = s₂ ∧ v₁ = v₂`).
-/
theorem ghost_non_interference
    {Γ Δ G e Δ' s ρ1 ρ2 s1 ρ1' v1 s2 ρ2' v2}
    (ht : HasType Γ Δ G .exec e Δ')
    (he1 : EvalCore s ρ1 e s1 ρ1' v1)
    (he2 : EvalCore s ρ2 e s2 ρ2' v2) :
    s1 = s2 ∧ v1 = v2 := by
  have hb1 := evalCore_implies_evalBare ht he1
  have hb2 := evalCore_implies_evalBare ht he2
  exact evalBare_deterministic hb1 hb2

end Sigillum
