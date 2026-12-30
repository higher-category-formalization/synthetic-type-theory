import FlatParameters.VertexComparison

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def meetPaths (z x y c p q : Form) := chain 0 z x c y p (back 0 z y c q)
def samePath :=
  lam (U 0) fun z => lam z fun x => lam z fun c => lam (eq x c) fun p =>
    let m := lam z fun y => lam (eq x y) fun q =>
      eq (meetPaths z x x y q q) (refl x)
    induction 0 z x m (refl (refl x)) c p
def samePathType :=
  all (U 0) fun z => all z fun x => all z fun c => all (eq x c) fun p =>
    eq (meetPaths z x x c p p) (refl x)

def unitPath :=
  lam (U 0) fun z => lam z fun x => lam z fun y => lam (eq x y) fun p =>
    let m := lam z fun w => lam (eq x w) fun q => eq (chain 0 z x x w (refl x) q) q
    induction 0 z x m (refl (refl x)) y p
def unitPathType :=
  all (U 0) fun z => all z fun x => all z fun y => all (eq x y) fun p =>
    eq (chain 0 z x x y (refl x) p) p
def moveBoth :=
  lam (U 0) fun z => lam z fun x => lam z fun y => lam z fun t =>
  lam (eq x y) fun p => lam (eq y t) fun q => lam (eq x y) fun r => lam (eq y t) fun s =>
  lam (eq p r) fun h => lam (eq q s) fun k =>
    let target := chain 0 z x y t p q
    let d := lam (eq x y) fun i => lam (eq p i) fun _ =>
      all (eq y t) fun j => arr (eq q j) (eq target (chain 0 z x y t i j))
    let m := lam (eq y t) fun j => lam (eq q j) fun _ => eq target (chain 0 z x y t p j)
    let c := lam (eq y t) fun j => lam (eq q j) (induction 0 (eq y t) q m (refl target) j)
    two (induction 0 (eq x y) p d c r h) s k
def moveBothType :=
  all (U 0) fun z => all z fun x => all z fun y => all z fun t =>
  all (eq x y) fun p => all (eq y t) fun q => all (eq x y) fun r => all (eq y t) fun s =>
  arr (eq p r) (arr (eq q s) (eq (chain 0 z x y t p q) (chain 0 z x y t r s)))
theorem samePathChecked : Every .empty (samePath 0) (samePathType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem unitPathChecked : Every .empty (unitPath 0) (unitPathType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem moveBothChecked : Every .empty (moveBoth 0) (moveBothType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Vertices
