import FlatParameters.RelativeSquare

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def up (a e d r i j : Form) := lam (eq i e) fun p => column a e d r i j (back 0 a i e p)
def across (a b d l i j : Form) := lam (eq j b) fun q => row a b d l i j (back 0 a j b q)
def combineSquare :=
  lam (logicalType 0) fun s => lam overlapType fun v =>
  grid lam fun a b e d l r h =>
  lam (all a fun i => all a fun j => mere (eq i j)) fun u =>
  lam a fun i => lam a fun j =>
    let p := eq i e
    let q := eq j b
    let k := four s p q (two u i e) (two u j b)
    let t := lam p fun w => lam q fun z =>
      five (six v a b e d l r) h i (back 0 a i e w) j (back 0 a j b z)
    four k (two d i j) (up a e d r i j) (across a b d l i j) t

def squareType := grid all fun a b e d l r _ =>
  arr (all a fun i => all a fun j => mere (eq i j)) (all a fun i => all a fun j =>
    answer (eq i e) (eq j b) (two d i j) (up a e d r i j) (across a b d l i j))

def squareInputs := arr (logicalType 0) (arr overlapType squareType)
theorem squareChecked : Every .empty (combineSquare 0) (squareInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def squareOp := evaluate (combineSquare 0) (eliminate 0) (overlap 0)
theorem squareTyped (Γ : Env) : Judges Γ squareOp (squareType 0) := by
  have h : Judges Γ (combineSquare 0) (squareInputs 0) := squareChecked.closed 0 Γ
  have t : Judges Γ (overlap 0) (overlapType 0) := overlapChecked.closed 0 Γ
  exact (h.app (eliminateTyped Γ 0)).app t

end RSTT.FlatParameters.Derivation.Relative
