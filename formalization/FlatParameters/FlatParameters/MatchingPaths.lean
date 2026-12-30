import FlatParameters.MatchingInversion

/-! Two compatibility calculations for initial markings. One
moves along the unique order comparison, the other compares path
evaluation with application of evaluation to a path. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def compareAt (i b a f g p : Form) :=
  eq (two (Relative.pointwise i a f g) p b)
    (ap (lam (maps i a) fun s => app s b) p)

def atPath := lam (U 0) fun i => lam i fun b => lam (arr i (U 0)) fun a =>
  let x := maps i a
  lam x fun f => lam x fun g => lam (eq f g) fun p =>
    let mot := lam x fun z => lam (eq f z) (compareAt i b a f z)
    induction 0 x f mot (refl (refl (app f b))) g p
def atPathType := all (U 0) fun i => all i fun b => all (arr i (U 0)) fun a =>
  let x := maps i a
  all x fun f => all x fun g => all (eq f g) (compareAt i b a f g)
theorem atPathChecked : Every .empty (atPath 0) (atPathType 0) :=
  validate (by unfold accepts; decide +kernel)

def relation (a g y c i j p : Form) :=
  let z := app g j
  let x := app g i
  eq (chain 0 a z x y (back 0 a x z (ap g p)) (app c i)) (app c j)
def atOrder := lam (U 0) fun o => lam (U 0) fun a =>
  lam (arr o a) fun g => lam a fun y => lam (all o fun r => eq (app g r) y) fun c =>
  lam o fun i => lam o fun j => lam (eq i j) fun p =>
    let m := lam o fun l => lam (eq i l) (relation a g y c i l)
    let e := app c i
    let v := chain 0 a (app g i) (app g i) y (refl (app g i)) e
    let h := back 0 (eq (app g i) y) e v (Seam.prepend a (app g i) y e)
    induction 0 o i m h j p
def atOrderType := all (U 0) fun o => all (U 0) fun a =>
  all (arr o a) fun g => all a fun y => all (all o fun r => eq (app g r) y) fun c =>
  all o fun i => all o fun j => all (eq i j) (relation a g y c i j)
theorem atOrderChecked : Every .empty (atOrder 0) (atOrderType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Matching
