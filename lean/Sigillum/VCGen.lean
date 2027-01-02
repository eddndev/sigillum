import Sigillum.Syntax

namespace Sigillum

/-- Machine state for bounded-arithmetic, slice-indexed, and ADT verification. -/
structure VState where
  vars : Nat → Int
  arrs : Nat → List Int
  vals : Nat → Val := fun _ => .unit

namespace VState

def setVar (st : VState) (x : Nat) (v : Int) : VState :=
  { st with vars := fun y => if y = x then v else st.vars y }

def setArr (st : VState) (a : Nat) (xs : List Int) : VState :=
  { st with arrs := fun y => if y = a then xs else st.arrs y }

def setVal (st : VState) (x : Nat) (v : Val) : VState :=
  { st with vals := fun y => if y = x then v else st.vals y }

/-- Bind multiple pattern variables to structured `Val` payload elements left-to-right. -/
def bindVals (st : VState) : List Nat → List Val → VState
  | x :: xs, v :: vs => (st.setVal x v).bindVals xs vs
  | _, _ => st

/-- Restore pattern-bound value registers back to their outer `stBefore` bindings. -/
def restoreVals (stAfter stBefore : VState) : List Nat → VState
  | [] => stAfter
  | x :: xs => (stAfter.setVal x (stBefore.vals x)).restoreVals stBefore xs

end VState

/-- Evaluate a list of structured-value expressions against machine state `st`. -/
def evalValFns (fns : List (VState → Val)) (st : VState) : List Val :=
  fns.map (fun f => f st)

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

mutual

/-- Structured verified imperative statement language (including ADTs and `while` loops). -/
inductive VStmt where
  | skip
  | assign (x : Nat) (rhs : VState → Int)
  | checkedArith (x : Nat) (s : Signedness) (w : PtrWidth) (iw : IntWidth)
      (op : ArithOp) (lhs rhs : VState → Int)
  | checkedLoad (x : Nat) (arr : Nat) (idx : VState → Int)
  | checkedStore (arr : Nat) (idx val : VState → Int)
  | structLit (x : Nat) (fields : List (VState → Val))
  | fieldProj (x : Nat) (src : VState → Val) (idx : Nat)
  | enumCtor (x : Nat) (tag : Nat) (payload : List (VState → Val))
  | matchEnum (scrut : VState → Val) (arms : List VMatchArm)
  | assertP (pred : VState → Prop)
  | seq (s1 s2 : VStmt)
  | ite (cond : VState → Bool) (thn els : VStmt)
  | whileLoop (cond : VState → Bool) (inv : VState → Prop) (meas : VState → Int) (body : VStmt)

/-- Match arm for verified imperative `matchEnum`, binding payload elements to `vals` registers. -/
inductive VMatchArm where
  | mk (binders : List Nat) (body : VStmt)

end

/--
Safe big-step operational semantics `SafeExec st cmd st'`.

A derivation exists only if execution terminates in finitely many steps AND
every arithmetic, slice bounds, ADT projection/match, and assertion check holds (zero UB).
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

  | structLit {st x fields} :
      SafeExec st (.structLit x fields)
        (st.setVal x (.structVal (evalValFns fields st)))

  | fieldProj {st x src idx fields v} :
      src st = .structVal fields →
      fields[idx]? = some v →
      SafeExec st (.fieldProj x src idx) (st.setVal x v)

  | enumCtor {st x tag payload} :
      SafeExec st (.enumCtor x tag payload)
        (st.setVal x (.enumVal tag (evalValFns payload st)))

  | matchEnum {st st1 scrut arms tag vals binders body} :
      scrut st = .enumVal tag vals →
      arms[tag]? = some (VMatchArm.mk binders body) →
      binders.length = vals.length →
      SafeExec (st.bindVals binders vals) body st1 →
      SafeExec st (.matchEnum scrut arms) (st1.restoreVals st binders)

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

mutual

/--
Total Weakest Precondition VC generator `wp cmd Q st`.

Produces the verification conditions enforcing:
- overflow-free / div-by-zero-free machine arithmetic (`arithSafe`),
- in-bounds slice loads/stores (`boundsSafe`),
- well-typed struct field projections and exhaustive enum matches (`wpArms`),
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
  | .structLit x fields, Q, st =>
      Q (st.setVal x (.structVal (evalValFns fields st)))
  | .fieldProj x src idx, Q, st =>
      ∃ fields v, src st = .structVal fields ∧ fields[idx]? = some v ∧ Q (st.setVal x v)
  | .enumCtor x tag payload, Q, st =>
      Q (st.setVal x (.enumVal tag (evalValFns payload st)))
  | .matchEnum scrut arms, Q, st =>
      ∃ tag vals, scrut st = .enumVal tag vals ∧ wpArms arms tag vals Q st
  | .assertP pred, Q, st => pred st ∧ Q st
  | .seq s1 s2, Q, st => wp s1 (wp s2 Q) st
  | .ite cond thn els, Q, st =>
      (cond st = true → wp thn Q st) ∧ (cond st = false → wp els Q st)
  | .whileLoop cond inv meas body, Q, st =>
      inv st ∧
      (∀ st0, inv st0 → cond st0 = true →
        0 ≤ meas st0 ∧ wp body (fun st1 => inv st1 ∧ meas st1 < meas st0) st0) ∧
      (∀ st0, inv st0 → cond st0 = false → Q st0)

/-- Weakest precondition dispatch across `VMatchArm` list indexed by enum `tag`. -/
def wpArms : List VMatchArm → Nat → List Val → (VState → Prop) → VState → Prop
  | [], _, _, _, _ => False
  | .mk binders body :: rest, tag, vals, Q, st =>
      match tag with
      | 0 =>
          binders.length = vals.length ∧
          wp body (fun st1 => Q (st1.restoreVals st binders)) (st.bindVals binders vals)
      | k + 1 =>
          wpArms rest k vals Q st

end

/-- Top-level verification condition for a function contract `(pre, body, post)`. -/
def vcgen (pre : VState → Prop) (body : VStmt) (post : VState → Prop) : Prop :=
  ∀ st, pre st → wp body post st

mutual

/-- Monotonicity of `wp`. -/
theorem wp_mono :
    ∀ (cmd : VStmt) {P Q : VState → Prop},
      (∀ st, P st → Q st) → ∀ st, wp cmd P st → wp cmd Q st
  | .skip, _, _, himp, st, h => himp st h
  | .assign _ _, _, _, himp, _, h => himp _ h
  | .checkedArith _ _ _ _ _ _ _, _, _, himp, _, ⟨hsafe, hq⟩ => ⟨hsafe, himp _ hq⟩
  | .checkedLoad _ _ _, _, _, himp, _, ⟨hb, hq⟩ => ⟨hb, himp _ hq⟩
  | .checkedStore _ _ _, _, _, himp, _, ⟨hb, hq⟩ => ⟨hb, himp _ hq⟩
  | .structLit _ _, _, _, himp, _, h => himp _ h
  | .fieldProj _ _ _, _, _, himp, _, ⟨fields, v, hsrc, hget, hq⟩ =>
      ⟨fields, v, hsrc, hget, himp _ hq⟩
  | .enumCtor _ _ _, _, _, himp, _, h => himp _ h
  | .matchEnum _ arms, _, _, himp, st, ⟨tag, vals, hscrut, hwp⟩ =>
      ⟨tag, vals, hscrut, wpArms_mono arms himp tag vals st hwp⟩
  | .assertP _, _, _, himp, _, ⟨hp, hq⟩ => ⟨hp, himp _ hq⟩
  | .seq s1 s2, _, _, himp, st, h =>
      wp_mono s1 (fun st' h' => wp_mono s2 himp st' h') st h
  | .ite _ thn els, _, _, himp, st, ⟨ht, he⟩ =>
      ⟨fun hc => wp_mono thn himp st (ht hc), fun hc => wp_mono els himp st (he hc)⟩
  | .whileLoop _ _ _ _, _, _, himp, _, ⟨hinit, hstep, hexit⟩ =>
      ⟨hinit, hstep, fun st0 hi hc => himp st0 (hexit st0 hi hc)⟩

/-- Monotonicity of `wpArms`. -/
theorem wpArms_mono :
    ∀ (arms : List VMatchArm) {P Q : VState → Prop},
      (∀ st, P st → Q st) →
      ∀ (tag : Nat) (vals : List Val) (st : VState),
        wpArms arms tag vals P st → wpArms arms tag vals Q st
  | [], _, _, _, _, _, _, h => False.elim h
  | .mk binders body :: rest, _, _, himp, tag, vals, st, h => by
      cases tag with
      | zero =>
          rcases h with ⟨hlen, hbody⟩
          exact ⟨hlen, wp_mono body (fun st1 h1 => himp _ h1) _ hbody⟩
      | succ k =>
          exact wpArms_mono rest himp k vals st h

end

mutual

/--
**Total Correctness & UB-Freedom Soundness Theorem for `wp`:**
If `wp cmd Q st` holds, then `cmd` terminates from `st` in a state `st'`
satisfying `SafeExec st cmd st'` (zero overflow, zero OOB, valid ADT projections/matches,
all assertions hold) and postcondition `Q st'`.
-/
theorem wp_total_soundness :
    ∀ (cmd : VStmt) (Q : VState → Prop) (st : VState),
      wp cmd Q st → ∃ st', SafeExec st cmd st' ∧ Q st'
  | .skip, _, st, h =>
      ⟨st, .skip, h⟩
  | .assign x rhs, _, st, h =>
      ⟨st.setVar x (rhs st), .assign, h⟩
  | .checkedArith x s w iw op lhs rhs, _, st, ⟨hsafe, hq⟩ =>
      ⟨st.setVar x (evalArith op (lhs st) (rhs st)), .checkedArith hsafe, hq⟩
  | .checkedLoad x arr idx, _, st, ⟨hb, hq⟩ =>
      ⟨st.setVar x ((st.arrs arr)[(idx st).toNat]'(boundsSafe_toNat_lt hb)),
        .checkedLoad hb, hq⟩
  | .checkedStore arr idx val, _, st, ⟨hb, hq⟩ =>
      ⟨st.setArr arr ((st.arrs arr).set (idx st).toNat (val st)), .checkedStore hb, hq⟩
  | .structLit x fields, _, st, h =>
      ⟨st.setVal x (.structVal (evalValFns fields st)), .structLit, h⟩
  | .fieldProj x src idx, _, st, ⟨fields, v, hsrc, hget, hq⟩ =>
      ⟨st.setVal x v, .fieldProj hsrc hget, hq⟩
  | .enumCtor x tag payload, _, st, h =>
      ⟨st.setVal x (.enumVal tag (evalValFns payload st)), .enumCtor, h⟩
  | .matchEnum scrut arms, Q, st, ⟨tag, vals, hscrut, hwp⟩ => by
      obtain ⟨binders, body, st1, hget, hlen, hexec, hq⟩ :=
        wpArms_total_soundness arms tag vals Q st hwp
      exact ⟨st1.restoreVals st binders, .matchEnum hscrut hget hlen hexec, hq⟩
  | .assertP _, _, st, ⟨hp, hq⟩ =>
      ⟨st, .assertP hp, hq⟩
  | .seq s1 s2, Q, st, h => by
      obtain ⟨st1, he1, hwp2⟩ := wp_total_soundness s1 (wp s2 Q) st h
      obtain ⟨st2, he2, hq⟩ := wp_total_soundness s2 Q st1 hwp2
      exact ⟨st2, .seq he1 he2, hq⟩
  | .ite cond thn els, Q, st, ⟨ht, he⟩ => by
      cases hc : cond st with
      | true =>
          obtain ⟨st', execT, hq⟩ := wp_total_soundness thn Q st (ht hc)
          exact ⟨st', .iteTrue hc execT, hq⟩
      | false =>
          obtain ⟨st', execE, hq⟩ := wp_total_soundness els Q st (he hc)
          exact ⟨st', .iteFalse hc execE, hq⟩
  | .whileLoop cond inv meas body, Q, st, ⟨hinit, hstep, hexit⟩ => by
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
                obtain ⟨st1, heBody, hi1, hlt⟩ := wp_total_soundness body _ st0 hwpBody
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
                obtain ⟨st1, heBody, hi1, hlt⟩ := wp_total_soundness body _ st0 hwpBody
                have hle0 := hle hc
                have hle1 : cond st1 = true → (meas st1).toNat ≤ k := by
                  intro hc1
                  obtain ⟨hnonneg1, _⟩ := hstep st1 hi1 hc1
                  omega
                obtain ⟨st2, heRest, hq⟩ := ihk st1 hi1 hle1
                exact ⟨st2, .whileTrue hc heBody heRest, hq⟩
      exact hloop (meas st).toNat st hinit (fun _ => Nat.le_refl _)

/-- Soundness of `wpArms` match-arm dispatch. -/
theorem wpArms_total_soundness :
    ∀ (arms : List VMatchArm) (tag : Nat) (vals : List Val) (Q : VState → Prop) (st : VState),
      wpArms arms tag vals Q st →
      ∃ binders body st1,
        arms[tag]? = some (VMatchArm.mk binders body) ∧
        binders.length = vals.length ∧
        SafeExec (st.bindVals binders vals) body st1 ∧
        Q (st1.restoreVals st binders)
  | [], _, _, _, _, h => False.elim h
  | .mk binders body :: rest, tag, vals, Q, st, h => by
      cases tag with
      | zero =>
          rcases h with ⟨hlen, hbody⟩
          obtain ⟨st1, hexec, hq⟩ := wp_total_soundness body _ _ hbody
          exact ⟨binders, body, st1, rfl, hlen, hexec, hq⟩
      | succ k =>
          obtain ⟨binders', body', st1, hget, hlen, hexec, hq⟩ :=
            wpArms_total_soundness rest k vals Q st h
          exact ⟨binders', body', st1, hget, hlen, hexec, hq⟩

end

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
  | structLit => cases h2; rfl
  | fieldProj hsrc1 hget1 =>
      cases h2 with
      | fieldProj hsrc2 hget2 =>
          rw [hsrc1] at hsrc2
          cases hsrc2
          rw [hget1] at hget2
          cases hget2
          rfl
  | enumCtor => cases h2; rfl
  | matchEnum hscrut1 hget1 _ _ ih =>
      cases h2 with
      | matchEnum hscrut2 hget2 _ hbody2 =>
          rw [hscrut1] at hscrut2
          cases hscrut2
          rw [hget1] at hget2
          cases hget2
          have heq := ih hbody2
          subst heq
          rfl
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

/-- Soundness of `vcgen`: a valid verification condition guarantees total UB-free execution. -/
theorem vcgen_sound {pre post : VState → Prop} {body : VStmt}
    (hvc : vcgen pre body post) :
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

/--
End-to-end ADT verification check (`SearchResult` lookup):
Matches a `SearchResult` enum (`Found(idx)` = tag `0`, `NotFound(pos)` = tag `1`),
discharges `checkedLoad` bounds from the path-sensitive `Found(idx)` match hypothesis,
packs a `{ found : Bool, value : Int }` struct via `structLit`, projects the `.value`
field via `fieldProj`, and concludes total UB-free execution via `vcgen_sound`.
-/
theorem verified_adt_search_lookup (st : VState)
    (hres :
      (∃ idx, st.vals 0 = .enumVal 0 [.int idx] ∧ boundsSafe (st.arrs 0) idx) ∨
      (∃ pos, st.vals 0 = .enumVal 1 [.int pos])) :
    let arrId : Nat := 0
    let resVar : Nat := 0
    let bVar : Nat := 1
    let elemVar : Nat := 0
    let pairVar : Nat := 2
    let outVar : Nat := 3
    let body : VStmt :=
      .matchEnum (fun s => s.vals resVar)
        [ .mk [bVar]
            (.seq
              (.checkedLoad elemVar arrId (fun s => (s.vals bVar).asInt))
              (.seq
                (.structLit pairVar [fun _ => .bool true, fun s => .int (s.vars elemVar)])
                (.fieldProj outVar (fun s => s.vals pairVar) 1))),
          .mk [bVar]
            (.seq
              (.structLit pairVar [fun _ => .bool false, fun s => s.vals bVar])
              (.fieldProj outVar (fun s => s.vals pairVar) 1)) ]
    let post : VState → Prop := fun st' =>
      (∀ idx (hb : boundsSafe (st.arrs arrId) idx),
        st.vals resVar = .enumVal 0 [.int idx] →
        st'.vals outVar = .int ((st.arrs arrId)[idx.toNat]'(boundsSafe_toNat_lt hb))) ∧
      (∀ pos,
        st.vals resVar = .enumVal 1 [.int pos] →
        st'.vals outVar = .int pos)
    ∃ st', SafeExec st body st' ∧ post st' := by
  intro arrId resVar bVar elemVar pairVar outVar body post
  let pre : VState → Prop := fun st0 =>
    st0 = st ∧
    ((∃ idx, st0.vals resVar = .enumVal 0 [.int idx] ∧ boundsSafe (st0.arrs arrId) idx) ∨
     (∃ pos, st0.vals resVar = .enumVal 1 [.int pos]))
  have hvc : vcgen pre body post := by
    intro st0 ⟨hst0, hbranch⟩
    subst hst0
    rcases hbranch with ⟨idx, hfound, hbounds⟩ | ⟨pos, hnotfound⟩
    · refine ⟨0, [.int idx], hfound, rfl, ?_⟩
      simp only [wp, VState.bindVals, VState.restoreVals, VState.setVal, VState.setVar,
        evalValFns, Val.asInt, List.map, arrId, bVar, elemVar, pairVar, outVar, post]
      refine ⟨hbounds, [.bool true, .int ((st0.arrs 0)[idx.toNat]'(boundsSafe_toNat_lt hbounds))],
        .int ((st0.arrs 0)[idx.toNat]'(boundsSafe_toNat_lt hbounds)), ?_, rfl, ?_⟩
      · simp
      · refine ⟨?_, ?_⟩
        · intro idx' hb' hfound'
          rw [hfound] at hfound'
          cases hfound'
          simp
        · intro pos' hnf'
          rw [hfound] at hnf'
          cases hnf'
    · refine ⟨1, [.int pos], hnotfound, rfl, ?_⟩
      simp only [wp, VState.bindVals, VState.restoreVals, VState.setVal,
        evalValFns, List.map, bVar, pairVar, outVar, post]
      refine ⟨[.bool false, .int pos], .int pos, ?_, rfl, ?_⟩
      · simp
      · refine ⟨?_, ?_⟩
        · intro idx' _ hf'
          rw [hnotfound] at hf'
          cases hf'
        · intro pos' hnf'
          rw [hnotfound] at hnf'
          cases hnf'
          simp
  exact vcgen_sound hvc st ⟨rfl, hres⟩

end Sigillum
