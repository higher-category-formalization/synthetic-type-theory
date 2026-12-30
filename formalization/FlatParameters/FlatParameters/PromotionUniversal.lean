import FlatParameters.PromotionRule

/-! Reduce the contraction of every outer horn fiber to an unbased recovery equation. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

def sideType (i b d : Form) := Geometry.edge i (bottom i b d)
def diagonalType (i d : Form) := Geometry.edge i (diagonal i d)
def sideAt (i b d : Form) := Geometry.eval i (bottom i b d) b
def diagonalAt (i b d : Form) := Geometry.eval i (diagonal i d) b
def fromDiag (i m d t : Form) := lam (diagonalType i d) (realize i m t)
def propAt (i b d q : Form) := all (sideType i b d) fun s => mere (app q s)
def only (i b d q : Form) := uniqueSide (two d b b) (sideType i b d) (sideAt i b d) q
def belongs (i b v d t q : Form) :=
  all (two d b b) fun x => app q (app (Geometry.canonical i b d v t) x)
def reconstruct (i b m v r h d t q : Form) :=
  recovers (pathSystem i m d) (Geometry.restrict i b m v r h d) q (fromDiag i m d t)
def universal (i b m v r h d q : Form) :=
  conclusion (sideType i b d) (diagonalType i d) (sideAt i b d) (diagonalAt i b d)
    (pathSystem i m d) (Geometry.restrict i b m v r h d) q

def firstInput (i b v d t : Form) :=
  let a := two d b b
  let k := sideAt i b d
  let f := Geometry.canonical i b d v t
  all a fun x => eq (app (compose a k f) x) x

def secondInput (i b m v r h d t : Form) :=
  sectionLaw (two d b b) (sideType i b d) (diagonalType i d) (sideAt i b d) (diagonalAt i b d)
    (Geometry.canonical i b d v t) (Geometry.restrict i b m v r h d) (fromDiag i m d t)

def params (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form →
       Form → Form → Form → Form → Form → Form → Form) :=
  system bind fun i b m v r h d => bind (liftData i m d) fun t =>
  bind (arr (sideType i b d) (U 0)) fun q =>
  bind (propAt i b d q) fun p => bind (only i b d q) fun u =>
  bind (firstInput i b v d t) fun x => bind (belongs i b v d t q) fun y =>
  bind (secondInput i b m v r h d t) fun z =>
  bind (reconstruct i b m v r h d t q) (k i b m v r h d t q p u x y z)

def solve := lam rule fun contract =>
  params lam fun i b m v r h d t q p u x y z w =>
    let f := Geometry.canonical i b d v t
    let s := six contract (two d b b) (sideType i b d) (diagonalType i d) (sideAt i b d)
      (diagonalAt i b d) f
    let k := six s (pathSystem i m d) (Geometry.restrict i b m v r h d) q p u x
    four k y (fromDiag i m d t) z w

def solveType := params all fun i b m v r h d _ q _ _ _ _ _ _ => universal i b m v r h d q
def solveArgs := arr rule solveType

theorem solveChecked : Every .empty (solve 0) (solveArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def solveOp := Expr.two .app (solve 0) Restricted.contractOp
theorem solveTyped (Γ : Env) : Judges Γ solveOp (solveType 0) := by
  have h : Judges Γ (solve 0) (solveArgs 0) := solveChecked.closed 0 Γ
  exact h.app (ruleTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Extension
