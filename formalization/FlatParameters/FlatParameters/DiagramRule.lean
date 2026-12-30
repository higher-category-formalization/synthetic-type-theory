import FlatParameters.DiagramJoin
import FlatParameters.CutComposition

namespace RSTT.FlatParameters.Derivation.Principal
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice CutComposition
set_option maxRecDepth 22000
set_option maxHeartbeats 5300000

def fiber (a m : Form) := lam a (segment a m)
def mapsOn (a m t : Form) := all a fun i => arr (app (fiber a m) i) (app t i)
def project (a m : Form) := lam a fun i => lam (segment a m i) fst
def joint (a b m v d x y : Form) := all a fun i =>
  eq (two x i (app (lam a (endpt a m d)) i)) (two y i (app (lam a (bottom a b m v)) i))

def long (a m d u i h : Form) :=
  let δ := thin a m d
  all a fun j => eq (app h (app δ j)) (app h (app δ (two (project a m) i (two u j i))))

def withEdges (a b e m v w d u f g i h : Form) :=
  Form.prod (trace a (lower a b m v) u f i h)
    (Form.prod (trace a (upper a e m w) u g i h) (long a m d u i h))

def diagrams (a b e m v w d u t : Form) :=
  all (mapsOn a m t) fun f => all (mapsOn a m t) fun g =>
  arr (joint a b m v d f g) (all a fun i =>
    sum (arr (tri a m) (app t i)) (withEdges a b e m v w d u f g i))

def expanded :=
  frameArgs all fun a b e m _ v w r d n =>
  all (assoc a m) fun h => arr (comm a m) (arr (comm a n)
  (arr (absorb a m n) (arr (topMeet a e m) (arr (packing a b e m v w r d n)
  (all (arr a (U 0)) fun t => arr (pointwise a b e m t)
    (diagrams a b e m v w d (cut a m h d) t))))))

theorem fieldsBeta : Conv (directType 0) (expanded 0) := by
  iterate 18 apply Conv.bind (Conv.refl _)
  iterate 2 refine .bind (.bind (.refl _) (.bind (.symm .beta) (.refl _))) ?_
  apply Conv.bind
  · exact .bind (.refl _) (.two (.two (.refl _) (.symm .beta)) (.two (.refl _) (.symm .beta)))
  iterate 5 apply Conv.bind (Conv.refl _)
  exact .two (.refl _) (.two (.refl _) (.two (.refl _) (.symm
    (.trans (.two .beta (.refl _)) (.trans .beta (.trans (.one (.two .beta (.refl _)))
      (.trans (.one .beta) .fst)))))))

theorem expandedSort : Every .empty (expanded 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem expandedTyped : Every .empty family (expanded 0) :=
  familyDirect.conv expandedSort fieldsBeta

end RSTT.FlatParameters.Derivation.Principal
