import FlatParameters.CutFamily

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! The exposed edge equations mention Pᵢ(cut(j,i)) and
Qᵢ(cut(j,i)) directly. -/

def trace (a edge u f i h : Form) :=
  all a fun j => eq (app h (app edge j)) (two f i (two u j i))

def fields (a b e m v w d u f g i h : Form) :=
  Form.prod (trace a (lower a b m v) u f i h)
    (Form.prod (trace a (upper a e m w) u g i h)
      (Relative.Shift.clippedEdge a m (thin a m d) h i))

def directType := familyArgs all fun a b e m _ v w _ d _ q _ _ _ _ _ t _ f g _ =>
  all a fun i =>
    sum (arr (tri a m) (app t i)) (fields a b e m v w d (cut a m q d) f g i)

theorem directBeta : Conv (familyType 0) (directType 0) := by
  iterate 23 apply Conv.bind (Conv.refl _)
  apply Conv.bind
  · exact .bind (.refl _) (.two (.refl _) .beta)
  · exact .bind (.bind (.refl _) (.two (.refl _) .beta)) (.refl _)

theorem directTyped : Every .empty (directType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem familyDirect : Every .empty family (directType 0) :=
  familyReady.conv directTyped directBeta

end RSTT.FlatParameters.Derivation.CutComposition
