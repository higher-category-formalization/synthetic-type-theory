import FlatParameters.CutFlatten

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

def atIndex :=
  lam flatType fun fill =>
  lam matchType fun p => lam (tailType true) fun l => lam (tailType false) fun k =>
  pointArgs lam fun a b e m s v w r d n u i z o up t seg f g h =>
  lam (packing a b e m v w r d n) fun rule =>
    let supply := fun y => two (six (six (six y a b e m s v) w r d n u i) z o up t seg f) g h
    let q := five (six fill a b e m s v) w r d n rule
    two (six q t seg (atCut a u i f) (atCut a u i g) (supply p) i) (supply l) (supply k)

def atIndexType := pointArgs all fun a b e m _ v w r d n u i _ _ _ t _ f g _ =>
  arr (packing a b e m v w r d n)
    (output a b e m v w d t (atCut a u i f) (atCut a u i g) i)

def atInputs := arr flatType
  (arr matchType (arr (tailType true) (arr (tailType false) atIndexType)))

theorem indexChecked : Every .empty (atIndex 0) (atInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def indexOp := four atIndex flatOp matchTerm (tailTerm true) (tailTerm false)
theorem indexReady : Every .empty (indexOp 0) (atIndexType 0) :=
  (((indexChecked.app flattenReady).app matchChecked).app tailLeftChecked).app tailRightChecked

end RSTT.FlatParameters.Derivation.CutComposition
