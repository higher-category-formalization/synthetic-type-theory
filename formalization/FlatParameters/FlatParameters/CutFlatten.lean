import FlatParameters.CutFields

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

def flatten :=
  lam extractType fun ex =>
  frameArgs lam fun a b e m s v w r d n =>
  lam (packing a b e m v w r d n) fun f =>
  lam (U 0) fun t => lam (condition a b e m t) fun seg =>
  lam (arr a t) fun x => lam (arr a t) fun y =>
  lam (eq (app x e) (app y b)) fun h => lam a fun i =>
  lam (Relative.Shift.tailAt a e n x i) fun u =>
  lam (Relative.Shift.tailAt a e n y i) fun z =>
    let q := two (six f t seg x y h i) u z
    six (four (six ex a b e m s v) w r d n) t x y h i q

def flatType := frameArgs all fun a b e m _ v w r d n =>
  arr (packing a b e m v w r d n)
  (all (U 0) fun t => arr (condition a b e m t)
  (all (arr a t) fun x => all (arr a t) fun y =>
    arr (eq (app x e) (app y b)) (all a fun i =>
    arr (Relative.Shift.tailAt a e n x i) (arr (Relative.Shift.tailAt a e n y i)
      (output a b e m v w d t x y i)))))

theorem flattenChecked : Every .empty (flatten 0) (arr extractType flatType 0) :=
  validate (by unfold accepts; decide +kernel)

def flatOp := app flatten extract
theorem flattenReady : Every .empty (flatOp 0) (flatType 0) :=
  flattenChecked.app extractChecked

end RSTT.FlatParameters.Derivation.CutComposition
