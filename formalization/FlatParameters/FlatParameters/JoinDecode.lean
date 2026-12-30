import FlatParameters.JoinCone

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Replace the decoded matching path by the original one,
using path induction in the underlying interval of the join. -/

def compare (p q h k : Form) := all p fun x => all q fun y =>
  eq (two h x y) (two k x y)

def revise :=
  lam (U 0) fun p => lam (U 0) fun q => maps 0 lam p q fun a u v h =>
  lam (agree p q u v) fun k => lam (compare p q h k) fun c =>
  lam (pointed p q a u v h) fun m =>
    let z := fst m
    let b := fst (snd m)
    let d := fst (snd (snd m))
    let e := snd (snd (snd m))
    let w := lam p fun x => lam q fun y =>
      let g := eq (app u x) (app v y)
      let fam := lam g (square a z (app u x) (app v y) (app b x) (app d y))
      carry 0 g fam (two h x y) (two e x y) (two k x y) (two c x y)
    pair (pointed p q a u v k) z (packCone p q a u v k z b d w)

def reviseType := all (U 0) fun p => all (U 0) fun q => maps 0 all p q fun a u v h =>
  all (agree p q u v) fun k => arr (compare p q h k)
    (arr (pointed p q a u v h) (pointed p q a u v k))

theorem reviseChecked : Every .empty (revise 0) (reviseType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Seam
