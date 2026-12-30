import FlatParameters.RelativeRaisedCompare

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! On the upper segment j∨i=j compare the diagonal of H
with its right edge. -/

def reflect :=
  lam coord fun c =>
  riseArgs lam fun a _ e m _ _ w r d n u _ t _ h i _ =>
  lam (links (tri a m) (rise a m n u h i) (axisMap true a m (vertical a e m w h))) fun p =>
  lam a fun j => lam (eq (two n j i) j) fun q =>
    let f := rise a m n u h i
    let y := app (thin a m d) j
    let z := app (upper a e m w) j
    let b := app d j
    let k := five (six c a m r (two n j i) j (four u j j i b)) j q j (refl j) b
    chain 0 t (app h y) (app f y) (app h z)
      (back 0 t (app f y) (app h y) (ap h k)) (app p y)

def abovePath (a e m w d n h i : Form) := all a fun j =>
  arr (eq (two n j i) j)
    (eq (app h (app (thin a m d) j)) (app h (app (upper a e m w) j)))

def reflectType := riseArgs all fun a _ e m _ _ w _ d n u _ _ _ h i _ =>
  arr (links (tri a m) (rise a m n u h i) (axisMap true a m (vertical a e m w h)))
    (abovePath a e m w d n h i)

theorem reflectChecked : Every .empty (reflect 0) (arr coord reflectType 0) :=
  validate (by unfold accepts; decide +kernel)

def reflected := Expr.two .app (reflect 0) (Sorting.coordinatePath 0).read
theorem reflectedReady : Every .empty reflected (reflectType 0) :=
  reflectChecked.app coordChecked

end RSTT.FlatParameters.Derivation.Relative.Shift
