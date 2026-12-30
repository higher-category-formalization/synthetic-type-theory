import FlatParameters.RelativeComparison

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! The endpoint of a path family to a constant can be changed.
Composition in this lemma eliminates the first path. -/

def thenPath (a x y z p q : Form) :=
  let m := lam a fun i => lam (eq x i) fun _ => arr (eq i z) (eq x z)
  app (induction 0 a x m (lam (eq x z) id) y p) q

def repeatAt (a x y p d : Form) :=
  thenPath a x y y p (thenPath a y x y (back 0 a x y p) d)

def cancel :=
  lam (U 0) fun a => lam a fun x => lam a fun y => lam (eq x y) fun p =>
    let m := lam a fun z => lam (eq x z) fun q =>
      all (eq x z) fun d => eq (repeatAt a x z q d) d
    induction 0 a x m (lam (eq x x) refl) y p
def cancelType := all (U 0) fun a => all a fun x => all a fun y => all (eq x y) fun p =>
  all (eq x y) fun d => eq (repeatAt a x y p d) d

theorem cancelChecked : Every .empty (cancel 0) (cancelType 0) :=
  validate (by unfold accepts; decide +kernel)

def endPaths (a f y : Form) := all a fun i => eq (app f i) y
def normalize :=
  lam cancelType fun c => lam (U 0) fun a => lam a fun i => lam (U 0) fun t =>
  lam (arr a t) fun f => lam t fun y => lam (endPaths a f y) fun h =>
  lam (eq (app f i) y) fun d =>
    let g := lam a fun j =>
      thenPath t (app f j) y y (app h j) (thenPath t y (app f i) y (back 0 t (app f i) y (app h i)) d)
    pair (sum (endPaths a f y) fun v => eq (app v i) d) g (five c t (app f i) y (app h i) d)

def normalizeType :=
  all (U 0) fun a => all a fun i => all (U 0) fun t => all (arr a t) fun f => all t fun y =>
  arr (endPaths a f y) (all (eq (app f i) y) fun d =>
    sum (endPaths a f y) fun v => eq (app v i) d)

theorem normalizeChecked : Every .empty (normalize 0) (arr cancelType normalizeType 0) :=
  validate (by unfold accepts; decide +kernel)

def normalized := app normalize cancel
theorem normalizedReady : Every .empty (normalized 0) (normalizeType 0) :=
  normalizeChecked.app cancelChecked

end RSTT.FlatParameters.Derivation.Relative
