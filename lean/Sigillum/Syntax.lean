import Sigillum.Types

namespace Sigillum

abbrev VarId := Nat
abbrev GhostVarId := Nat

/-- Static verification mode governing world separation (Section 3.1). -/
inductive Mode where
  /-- Compiled runtime systems code. -/
  | exec
  /-- Pure total mathematical specification (erased). -/
  | spec
  /-- Total proof reasoning block (erased). -/
  | proof
  deriving DecidableEq, Repr

namespace Mode

def isErased : Mode → Bool
  | .exec => false
  | .spec => true
  | .proof => true

end Mode

/-- Affine ownership and active borrow state for an `Exec` variable. -/
inductive PermState where
  | owned
  | moved
  | sharedLoan (active : Nat)
  | mutLoan
  deriving DecidableEq, Repr

/-- Core arithmetic and comparison operators. -/
inductive BinOp where
  | add
  | sub
  | mul
  | eq
  | lt
  | le
  deriving DecidableEq, Repr

/-- Structured runtime and logical values, including structs and tagged enums. -/
inductive Val where
  | unit
  | bool (b : Bool)
  | int (v : Int)
  | structVal (fields : List Val)
  | enumVal (tag : Nat) (payload : List Val)
  deriving Repr

/-- Integer projection of a structured value (used for arithmetic and tag inspection). -/
def Val.asInt : Val → Int
  | .unit => 0
  | .bool b => if b then 1 else 0
  | .int v => v
  | .structVal _ => 0
  | .enumVal tag _ => Int.ofNat tag

mutual

/-- Structural boolean equality on `Val`. -/
def Val.beq : Val → Val → Bool
  | .unit, .unit => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .structVal fs1, .structVal fs2 => valListBeq fs1 fs2
  | .enumVal t1 ps1, .enumVal t2 ps2 => (t1 == t2) && valListBeq ps1 ps2
  | _, _ => false

/-- Structural boolean equality on lists of `Val`. -/
def valListBeq : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => Val.beq x y && valListBeq xs ys
  | _, _ => false

end

mutual

theorem Val.beq_eq_true : ∀ (a b : Val), Val.beq a b = true ↔ a = b
  | .unit, .unit => by simp [Val.beq]
  | .unit, .bool _ => by simp [Val.beq]
  | .unit, .int _ => by simp [Val.beq]
  | .unit, .structVal _ => by simp [Val.beq]
  | .unit, .enumVal _ _ => by simp [Val.beq]
  | .bool _, .unit => by simp [Val.beq]
  | .bool a, .bool b => by simp [Val.beq]
  | .bool _, .int _ => by simp [Val.beq]
  | .bool _, .structVal _ => by simp [Val.beq]
  | .bool _, .enumVal _ _ => by simp [Val.beq]
  | .int _, .unit => by simp [Val.beq]
  | .int _, .bool _ => by simp [Val.beq]
  | .int a, .int b => by simp [Val.beq]
  | .int _, .structVal _ => by simp [Val.beq]
  | .int _, .enumVal _ _ => by simp [Val.beq]
  | .structVal _, .unit => by simp [Val.beq]
  | .structVal _, .bool _ => by simp [Val.beq]
  | .structVal _, .int _ => by simp [Val.beq]
  | .structVal fs1, .structVal fs2 => by
      simp only [Val.beq, Val.structVal.injEq]
      exact valListBeq_eq_true fs1 fs2
  | .structVal _, .enumVal _ _ => by simp [Val.beq]
  | .enumVal _ _, .unit => by simp [Val.beq]
  | .enumVal _ _, .bool _ => by simp [Val.beq]
  | .enumVal _ _, .int _ => by simp [Val.beq]
  | .enumVal _ _, .structVal _ => by simp [Val.beq]
  | .enumVal t1 ps1, .enumVal t2 ps2 => by
      simp only [Val.beq, Bool.and_eq_true, beq_iff_eq, Val.enumVal.injEq]
      rw [valListBeq_eq_true ps1 ps2]

theorem valListBeq_eq_true : ∀ (xs ys : List Val), valListBeq xs ys = true ↔ xs = ys
  | [], [] => by simp [valListBeq]
  | [], _ :: _ => by simp [valListBeq]
  | _ :: _, [] => by simp [valListBeq]
  | x :: xs, y :: ys => by
      simp only [valListBeq, Bool.and_eq_true, List.cons.injEq]
      rw [Val.beq_eq_true x y, valListBeq_eq_true xs ys]

end

instance : DecidableEq Val := fun a b =>
  if h : Val.beq a b = true then
    isTrue ((Val.beq_eq_true a b).mp h)
  else
    isFalse (fun heq => h ((Val.beq_eq_true a b).mpr heq))

mutual

/-- Core elaborated expression/statement AST combining Exec, Spec, and Proof worlds. -/
inductive CoreExpr where
  | unitVal
  | boolVal (b : Bool)
  | intVal (v : Int)
  | var (x : VarId)
  | ghostVar (g : GhostVarId)
  | view (x : VarId)
  | binOp (op : BinOp) (lhs rhs : CoreExpr)
  | structLit (fields : List CoreExpr)
  | fieldProj (expr : CoreExpr) (idx : Nat)
  | enumCtor (tag : Nat) (payload : List CoreExpr)
  | matchEnum (scrut : CoreExpr) (arms : List CoreArm)
  | matchSpec (scrut : CoreExpr) (arms : List SpecArm)
  | letExec (x : VarId) (ty : TyExec) (rhs body : CoreExpr)
  | letGhost (g : GhostVarId) (sort : SortSpec) (rhs body : CoreExpr)
  | assign (x : VarId) (rhs : CoreExpr)
  | borrowShared (r x : VarId) (body : CoreExpr)
  | borrowMut (m x : VarId) (body : CoreExpr)
  | ifExpr (cond thn els : CoreExpr)
  | assertStmt (pred next : CoreExpr)
  | proofBlock (proofBody next : CoreExpr)
  | seq (e1 e2 : CoreExpr)
  deriving Repr

/-- Match arm in `Mode.exec`, binding payload elements to executable variables. -/
inductive CoreArm where
  | mk (binders : List VarId) (body : CoreExpr)
  deriving Repr

/-- Match arm in `Mode.spec`/`Mode.proof`, binding payload elements to ghost variables. -/
inductive SpecArm where
  | mk (binders : List GhostVarId) (body : CoreExpr)
  deriving Repr

end

mutual

/-- Bare-metal erased AST (MIR input): syntactically free of all Ghost/Spec/Proof nodes. -/
inductive BareExpr where
  | unitVal
  | boolVal (b : Bool)
  | intVal (v : Int)
  | var (x : VarId)
  | binOp (op : BinOp) (lhs rhs : BareExpr)
  | structLit (fields : List BareExpr)
  | fieldProj (expr : BareExpr) (idx : Nat)
  | enumCtor (tag : Nat) (payload : List BareExpr)
  | matchEnum (scrut : BareExpr) (arms : List BareArm)
  | letExec (x : VarId) (rhs body : BareExpr)
  | assign (x : VarId) (rhs : BareExpr)
  | borrowShared (r x : VarId) (body : BareExpr)
  | borrowMut (m x : VarId) (body : BareExpr)
  | ifExpr (cond thn els : BareExpr)
  | seq (e1 e2 : BareExpr)
  deriving Repr

/-- Erased executable match arm (MIR input). -/
inductive BareArm where
  | mk (binders : List VarId) (body : BareExpr)
  deriving Repr

end

end Sigillum
