import Sigillum.Types

namespace Sigillum

/-- Machine state for bounded-arithmetic and slice-indexed verification. -/
structure VState where
  vars : Nat → Int
  arrs : Nat → List Int

namespace VState

def setVar (st : VState) (x : Nat) (v : Int) : VState :=
  { st with vars := fun y => if y = x then v else st.vars y }

def setArr (st : VState) (a : Nat) (xs : List Int) : VState :=
  { st with arrs := fun y => if y = a then xs else st.arrs y }

end VState

/-- Checked machine arithmetic operations subject to static safety VCs. -/
inductive ArithOp where
  | add
  | sub
  | mul
  | div
  | rem
  deriving DecidableEq, Repr

/-- Exact mathematical result of a checked arithmetic operation. -/
def evalArith (op : ArithOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => Int.tdiv a b
  | .rem => Int.tmod a b

/--
Static safety obligation (VC) guaranteeing an `Exec` arithmetic operation
produces neither overflow (`nuw`/`nsw`) nor division-by-zero / `MIN / -1` (`#DE`)
and lands strictly within the target machine integer bounds.
-/
def arithSafe (s : Signedness) (w : PtrWidth) (iw : IntWidth)
    (op : ArithOp) (a b : Int) : Prop :=
  match op with
  | .add => inBounds s w iw (a + b)
  | .sub => inBounds s w iw (a - b)
  | .mul => inBounds s w iw (a * b)
  | .div =>
      b ≠ 0 ∧ (s = .signed → ¬(a = intMin s w iw ∧ b = -1)) ∧
      inBounds s w iw (Int.tdiv a b)
  | .rem =>
      b ≠ 0 ∧ (s = .signed → ¬(a = intMin s w iw ∧ b = -1)) ∧
      inBounds s w iw (Int.tmod a b)

/-- Static bounds obligation guaranteeing `0 ≤ idx < xs.length` (zero runtime bounds check). -/
def boundsSafe (xs : List Int) (idx : Int) : Prop :=
  0 ≤ idx ∧ idx < Int.ofNat xs.length

/-- Witness lemma proving `boundsSafe` justifies unchecked indexing `xs[idx.toNat]'_`. -/
theorem boundsSafe_toNat_lt {xs : List Int} {idx : Int} (h : boundsSafe xs idx) :
    idx.toNat < xs.length := by
  rcases h with ⟨h0, hlt⟩
  cases idx with
  | ofNat n =>
      exact Int.ofNat_lt.mp hlt
  | negSucc n =>
      cases h0

/-- Structured verified imperative statement language (including `while` with `invariant` + `decreases`). -/
inductive VStmt where
  | skip
  | assign (x : Nat) (rhs : VState → Int)
  | checkedArith (x : Nat) (s : Signedness) (w : PtrWidth) (iw : IntWidth)
      (op : ArithOp) (lhs rhs : VState → Int)
  | checkedLoad (x : Nat) (arr : Nat) (idx : VState → Int)
  | checkedStore (arr : Nat) (idx val : VState → Int)
  | assertP (pred : VState → Prop)
  | seq (s1 s2 : VStmt)
  | ite (cond : VState → Bool) (thn els : VStmt)
  | whileLoop (cond : VState → Bool) (inv : VState → Prop) (meas : VState → Int) (body : VStmt)

/--
Safe big-step operational semantics `SafeExec st cmd st'`.

A derivation exists only if execution terminates in finitely many steps AND
every arithmetic, slice bounds, and assertion check holds (zero UB).
-/
inductive SafeExec : VState → VStmt → VState → Prop where
  | skip {st} :
      SafeExec st .skip st

  | assign {st x rhs} :
      SafeExec st (.assign x rhs) (st.setVar x (rhs st))

  | checkedArith {st x s w iw op lhs rhs} :
      arithSafe s w iw op (lhs st) (rhs st) →
      SafeExec st (.checkedArith x s w iw op lhs rhs)
        (st.setVar x (evalArith op (lhs st) (rhs st)))

  | checkedLoad {st x arr idx} (hb : boundsSafe (st.arrs arr) (idx st)) :
      SafeExec st (.checkedLoad x arr idx)
        (st.setVar x ((st.arrs arr)[(idx st).toNat]'(boundsSafe_toNat_lt hb)))

  | checkedStore {st arr idx val} :
      boundsSafe (st.arrs arr) (idx st) →
      SafeExec st (.checkedStore arr idx val)
        (st.setArr arr ((st.arrs arr).set (idx st).toNat (val st)))

  | assertP {st pred} :
      pred st →
      SafeExec st (.assertP pred) st

  | seq {st st1 st2 s1 s2} :
      SafeExec st s1 st1 →
      SafeExec st1 s2 st2 →
      SafeExec st (.seq s1 s2) st2

  | iteTrue {st st' cond thn els} :
      cond st = true →
      SafeExec st thn st' →
      SafeExec st (.ite cond thn els) st'

  | iteFalse {st st' cond thn els} :
      cond st = false →
      SafeExec st els st' →
      SafeExec st (.ite cond thn els) st'

  | whileFalse {st cond inv meas body} :
      cond st = false →
      SafeExec st (.whileLoop cond inv meas body) st

  | whileTrue {st st1 st2 cond inv meas body} :
      cond st = true →
      SafeExec st body st1 →
      SafeExec st1 (.whileLoop cond inv meas body) st2 →
      SafeExec st (.whileLoop cond inv meas body) st2

/--
Total Weakest Precondition VC generator `wp cmd Q st`.

Produces the verification conditions enforcing:
- overflow-free / div-by-zero-free machine arithmetic (`arithSafe`),
- in-bounds slice loads/stores (`boundsSafe`),
- user assertions (`assertP`),
- loop invariants (`VC-Init`, `VC-Preservation`, `VC-Post`), and
- well-founded loop termination (`0 ≤ meas st ∧ meas st' < meas st`).
-/
def wp : VStmt → (VState → Prop) → VState → Prop
  | .skip, Q, st => Q st
  | .assign x rhs, Q, st => Q (st.setVar x (rhs st))
  | .checkedArith x s w iw op lhs rhs, Q, st =>
      arithSafe s w iw op (lhs st) (rhs st) ∧
      Q (st.setVar x (evalArith op (lhs st) (rhs st)))
  | .checkedLoad x arr idx, Q, st =>
      ∃ hb : boundsSafe (st.arrs arr) (idx st),
        Q (st.setVar x ((st.arrs arr)[(idx st).toNat]'(boundsSafe_toNat_lt hb)))
  | .checkedStore arr idx val, Q, st =>
      boundsSafe (st.arrs arr) (idx st) ∧
      Q (st.setArr arr ((st.arrs arr).set (idx st).toNat (val st)))
  | .assertP pred, Q, st => pred st ∧ Q st
  | .seq s1 s2, Q, st => wp s1 (wp s2 Q) st
  | .ite cond thn els, Q, st =>
      (cond st = true → wp thn Q st) ∧ (cond st = false → wp els Q st)
  | .whileLoop cond inv meas body, Q, st =>
      inv st ∧
      (∀ st0, inv st0 → cond st0 = true →
        0 ≤ meas st0 ∧ wp body (fun st1 => inv st1 ∧ meas st1 < meas st0) st0) ∧
      (∀ st0, inv st0 → cond st0 = false → Q st0)

/-- Monotonicity of `wp`. -/
theorem wp_mono {cmd : VStmt} {P Q : VState → Prop}
    (himp : ∀ st, P st → Q st) : ∀ st, wp cmd P st → wp cmd Q st := by
  induction cmd generalizing P Q with
  | skip =>
      intro st h; exact himp st h
  | assign x rhs =>
      intro st h; exact himp _ h
  | checkedArith x s w iw op lhs rhs =>
      intro st ⟨hsafe, hq⟩; exact ⟨hsafe, himp _ hq⟩
  | checkedLoad x arr idx =>
      intro st ⟨hb, hq⟩; exact ⟨hb, himp _ hq⟩
  | checkedStore arr idx val =>
      intro st ⟨hb, hq⟩; exact ⟨hb, himp _ hq⟩
  | assertP pred =>
      intro st ⟨hp, hq⟩; exact ⟨hp, himp _ hq⟩
  | seq s1 s2 ih1 ih2 =>
      intro st h
      exact ih1 (fun st' h' => ih2 himp st' h') st h
  | ite cond thn els iht ihe =>
      intro st ⟨ht, he⟩
      exact ⟨fun hc => iht himp st (ht hc), fun hc => ihe himp st (he hc)⟩
  | whileLoop cond inv meas body _ =>
      intro st ⟨hinit, hstep, hexit⟩
      exact ⟨hinit, hstep, fun st0 hi hc => himp st0 (hexit st0 hi hc)⟩

/--
**Total Correctness & UB-Freedom Soundness Theorem for `wp`:**
If `wp cmd Q st` holds, then `cmd` terminates from `st` in a state `st'`
satisfying `SafeExec st cmd st'` (zero overflow, zero OOB, all assertions hold)
and postcondition `Q st'`.
-/
theorem wp_total_soundness (cmd : VStmt) :
    ∀ (Q : VState → Prop) (st : VState),
      wp cmd Q st → ∃ st', SafeExec st cmd st' ∧ Q st' := by
  induction cmd with
  | skip =>
      intro Q st h
      exact ⟨st, .skip, h⟩
  | assign x rhs =>
      intro Q st h
      exact ⟨st.setVar x (rhs st), .assign, h⟩
  | checkedArith x s w iw op lhs rhs =>
      intro Q st ⟨hsafe, hq⟩
      exact ⟨st.setVar x (evalArith op (lhs st) (rhs st)), .checkedArith hsafe, hq⟩
  | checkedLoad x arr idx =>
      intro Q st ⟨hb, hq⟩
      exact ⟨st.setVar x ((st.arrs arr)[(idx st).toNat]'(boundsSafe_toNat_lt hb)),
        .checkedLoad hb, hq⟩
  | checkedStore arr idx val =>
      intro Q st ⟨hb, hq⟩
      exact ⟨st.setArr arr ((st.arrs arr).set (idx st).toNat (val st)), .checkedStore hb, hq⟩
  | assertP pred =>
      intro Q st ⟨hp, hq⟩
      exact ⟨st, .assertP hp, hq⟩
  | seq s1 s2 ih1 ih2 =>
      intro Q st h
      obtain ⟨st1, he1, hwp2⟩ := ih1 (wp s2 Q) st h
      obtain ⟨st2, he2, hq⟩ := ih2 Q st1 hwp2
      exact ⟨st2, .seq he1 he2, hq⟩
  | ite cond thn els iht ihe =>
      intro Q st ⟨ht, he⟩
      cases hc : cond st with
      | true =>
          obtain ⟨st', execT, hq⟩ := iht Q st (ht hc)
          exact ⟨st', .iteTrue hc execT, hq⟩
      | false =>
          obtain ⟨st', execE, hq⟩ := ihe Q st (he hc)
          exact ⟨st', .iteFalse hc execE, hq⟩
  | whileLoop cond inv meas body ihBody =>
      intro Q st ⟨hinit, hstep, hexit⟩
      -- Strong induction on the well-founded natural measure `(meas st).toNat`.
      have hloop :
          ∀ (n : Nat) (st0 : VState),
            inv st0 →
            (cond st0 = true → (meas st0).toNat ≤ n) →
            ∃ st', SafeExec st0 (.whileLoop cond inv meas body) st' ∧ Q st' := by
        intro n
        induction n with
        | zero =>
            intro st0 hi hle
            cases hc : cond st0 with
            | false =>
                exact ⟨st0, .whileFalse hc, hexit st0 hi hc⟩
            | true =>
                obtain ⟨hnonneg, hwpBody⟩ := hstep st0 hi hc
                obtain ⟨st1, heBody, hi1, hlt⟩ := ihBody _ st0 hwpBody
                have hle0 := hle hc
                have hmeas0 : meas st0 = 0 := by omega
                cases hc1 : cond st1 with
                | false =>
                    exact ⟨st1, .whileTrue hc heBody (.whileFalse hc1), hexit st1 hi1 hc1⟩
                | true =>
                    obtain ⟨hnonneg1, _⟩ := hstep st1 hi1 hc1
                    omega
        | succ k ihk =>
            intro st0 hi hle
            cases hc : cond st0 with
            | false =>
                exact ⟨st0, .whileFalse hc, hexit st0 hi hc⟩
            | true =>
                obtain ⟨hnonneg, hwpBody⟩ := hstep st0 hi hc
                obtain ⟨st1, heBody, hi1, hlt⟩ := ihBody _ st0 hwpBody
                have hle0 := hle hc
                have hle1 : cond st1 = true → (meas st1).toNat ≤ k := by
                  intro hc1
                  obtain ⟨hnonneg1, _⟩ := hstep st1 hi1 hc1
                  omega
                obtain ⟨st2, heRest, hq⟩ := ihk st1 hi1 hle1
                exact ⟨st2, .whileTrue hc heBody heRest, hq⟩
      exact hloop (meas st).toNat st hinit (fun _ => Nat.le_refl _)

/-- Determinism of `SafeExec`: every terminating execution reaches a unique final state. -/
theorem safeExec_deterministic {st cmd st1 st2}
    (h1 : SafeExec st cmd st1) (h2 : SafeExec st cmd st2) :
    st1 = st2 := by
  induction h1 generalizing st2 with
  | skip => cases h2; rfl
  | assign => cases h2; rfl
  | checkedArith _ => cases h2; rfl
  | checkedLoad _ => cases h2; rfl
  | checkedStore _ => cases h2; rfl
  | assertP _ => cases h2; rfl
  | seq _ _ ih1 ih2 =>
      cases h2 with
      | seq h2a h2b =>
          have heq := ih1 h2a
          subst heq
          exact ih2 h2b
  | iteTrue hc _ ih =>
      cases h2 with
      | iteTrue _ h2t => exact ih h2t
      | iteFalse hc2 _ => rw [hc] at hc2; cases hc2
  | iteFalse hc _ ih =>
      cases h2 with
      | iteTrue hc2 _ => rw [hc] at hc2; cases hc2
      | iteFalse _ h2e => exact ih h2e
  | whileFalse hc =>
      cases h2 with
      | whileFalse _ => rfl
      | whileTrue hc2 _ _ => rw [hc] at hc2; cases hc2
  | whileTrue hc _ _ ihb ihr =>
      cases h2 with
      | whileFalse hc2 => rw [hc] at hc2; cases hc2
      | whileTrue _ h2b h2r =>
          have heq := ihb h2b
          subst heq
          exact ihr h2r

/-- Soundness of a `sealed fn` contract: if `Pre → wp body Post`, every call satisfies total correctness. -/
theorem sealed_fn_sound {pre post : VState → Prop} {body : VStmt}
    (hvc : ∀ st, pre st → wp body post st) :
    ∀ st, pre st → ∃ st', SafeExec st body st' ∧ post st' :=
  fun st hpre => wp_total_soundness body post st (hvc st hpre)

/--
Concrete end-to-end verification check: a `u64` counting loop
(`i = 0; while i < n { i = i + 1; }`) proved overflow-free and terminating via `sealed_fn_sound`.
-/
theorem verified_u64_count_loop (st : VState)
    (hn : inBounds .unsigned .w64 .b64 (st.vars 1)) :
    let iVar : Nat := 0
    let nVar : Nat := 1
    let inv : VState → Prop := fun st0 =>
      0 ≤ st0.vars iVar ∧ st0.vars iVar ≤ st0.vars nVar ∧
      st0.vars nVar = st.vars nVar ∧
      inBounds .unsigned .w64 .b64 (st0.vars nVar)
    let body : VStmt :=
      .seq
        (.assign iVar (fun _ => 0))
        (.whileLoop
          (fun st0 => decide (st0.vars iVar < st0.vars nVar))
          inv
          (fun st0 => st0.vars nVar - st0.vars iVar)
          (.checkedArith iVar .unsigned .w64 .b64 .add (fun st0 => st0.vars iVar) (fun _ => 1)))
    ∃ st', SafeExec st body st' ∧ st'.vars iVar = st.vars nVar := by
  intro iVar nVar inv body
  have h10 : ¬((1 : Nat) = 0) := by decide
  have hvc :
      ∀ stInit, stInit = st →
        wp body (fun st' => st'.vars iVar = st.vars nVar) stInit := by
    intro stInit heq
    subst heq
    simp only [body, inv, wp, VState.setVar, iVar, nVar, arithSafe, evalArith, inBounds, intMin,
      intMax, IntWidth.bits, IntWidth.bytes] at *
    refine ⟨?_, ?_, ?_⟩
    · simp only [↓reduceIte, h10]
      exact ⟨by omega, by omega, trivial, by omega, by omega⟩
    · intro st0 ⟨hi0, hle, hneq, hn0⟩ hcond
      have hlt : st0.vars 0 < st0.vars 1 := by
        simpa [decide_eq_true_eq] using hcond
      refine ⟨by omega, ⟨by omega, by omega⟩, ?_⟩
      simp only [↓reduceIte, h10]
      exact ⟨⟨by omega, by omega, hneq, hn0⟩, by omega⟩
    · intro st0 ⟨hi0, hle, hneq, _⟩ hcond
      have hge : ¬(st0.vars 0 < st0.vars 1) := by
        simpa [decide_eq_false_iff_not] using hcond
      omega
  exact sealed_fn_sound hvc st rfl

end Sigillum
