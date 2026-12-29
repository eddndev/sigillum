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

/-- Core elaborated expression/statement AST combining Exec, Spec, and Proof worlds. -/
inductive CoreExpr where
  | unitVal
  | boolVal (b : Bool)
  | intVal (v : Int)
  | var (x : VarId)
  | ghostVar (g : GhostVarId)
  | view (x : VarId)
  | binOp (op : BinOp) (lhs rhs : CoreExpr)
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

/-- Bare-metal erased AST (MIR input): syntactically free of all Ghost/Spec/Proof nodes. -/
inductive BareExpr where
  | unitVal
  | boolVal (b : Bool)
  | intVal (v : Int)
  | var (x : VarId)
  | binOp (op : BinOp) (lhs rhs : BareExpr)
  | letExec (x : VarId) (rhs body : BareExpr)
  | assign (x : VarId) (rhs : BareExpr)
  | borrowShared (r x : VarId) (body : BareExpr)
  | borrowMut (m x : VarId) (body : BareExpr)
  | ifExpr (cond thn els : BareExpr)
  | seq (e1 e2 : BareExpr)
  deriving DecidableEq, Repr

end Sigillum
