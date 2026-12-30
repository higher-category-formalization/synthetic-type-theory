import FlatParameters.RelativeTail

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def tailForCompose :=
  longArgs all fun a _ e m _ _ _ _ d n _ _ _ _ _ _ _ _ h i _ _ =>
    tailAt a e n (compose a h (thin a m d)) i

def clipForCompose :=
  longArgs all fun a _ _ m _ _ _ _ d _ _ _ _ _ _ _ _ _ h i _ _ =>
    clippedFamily a m (compose a h (thin a m d)) i

def clippedEdge (a m k h i : Form) :=
  all a fun j => eq (app h (app k j)) (app h (app k (two m j i)))

def diagonalType :=
  longArgs all fun a _ _ m _ _ _ _ d _ _ _ _ _ _ _ _ _ h i _ _ =>
    clippedEdge a m (thin a m d) h i

theorem tailBeta : Conv (tailForCompose 0) (inheritedType 0) := by
  iterate 23 apply Conv.bind (Conv.refl _)
  exact .two .beta .beta

theorem clipBeta : Conv (clipForCompose 0) (diagonalType 0) := by
  iterate 23 apply Conv.bind (Conv.refl _)
  exact .two .beta .beta

theorem tailForComposeTyped : Every .empty (tailForCompose 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem diagonalTypeTyped : Every .empty (diagonalType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

def longTerm :=
  lam cutType fun p => lam tailForCompose fun k =>
  longArgs lam fun a b e m s v w r d n u high rep low mh abs t seg h i l z =>
    let q := four (six (six k a b e m s v) w r d n u high) rep low mh abs
    let result := six q t seg h i l z
    let op := six (six p a b e m s v) w r d n low mh
    six op abs t seg (compose a h (thin a m d)) i result

def longInputs := arr cutType (arr tailForCompose clipForCompose)
theorem longChecked : Every .empty (longTerm 0) (longInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def longOp := evaluate (longTerm 0) cutOp inheritOp
theorem longTyped (Γ : Env) : Judges Γ longOp (diagonalType 0) := by
  have h : Judges Γ (longTerm 0) (longInputs 0) := longChecked.closed 0 Γ
  have a : Judges Γ (tailForCompose 0) (.univ 1) := tailForComposeTyped.closed 0 Γ
  have d : Judges Γ (diagonalType 0) (.univ 1) := diagonalTypeTyped.closed 0 Γ
  have r : Judges Γ longOp (clipForCompose 0) :=
    (h.app (cutTyped Γ)).app ((inheritTyped Γ).conv a tailBeta.symm)
  exact r.conv d clipBeta

end RSTT.FlatParameters.Derivation.Relative.Shift
