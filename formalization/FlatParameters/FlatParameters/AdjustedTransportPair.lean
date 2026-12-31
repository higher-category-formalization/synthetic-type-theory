import FlatParameters.AdjustedTransportMotion

/-! Eliminate both paths that normalize the endpoints of a segment. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Transport35.Square (horizontal diag)

namespace Pair
def total (i x y : Form) := all i fun u => all (eq u x) fun _ =>
  all i fun v => arr (eq y v) (U 0)
def atBoth (i x y d : Form) :=
  all i fun u => all (eq u x) fun p =>
  all i fun v => all (eq y v) fun q => four d u p v q
def data (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (Relative.isSet i) fun s => k i fun x => k i fun y =>
  k (total i x y) fun d => k (four d x (refl x) y (refl y)) (body i s x y d)
def rule := data all fun i _ x y d _ => atBoth i x y d
def proof := data lam fun i s x y d c =>
  let target := lam i fun u => all (eq u x) fun p => four d u p y (refl y)
  let atX := lam (eq x x) fun p =>
    carry 0 (eq x x) (lam (eq x x) fun l => four d x l y (refl y))
      (refl x) c p (four s x x (refl x) p)
  lam i fun u => lam (eq u x) fun p =>
    let h := app (carry 0 i target x atX u (back 0 i u x p)) p
    lam i fun v => lam (eq y v) fun q => induction 0 i y (two d u p) h v q

theorem checked : Every .empty (proof 0) (rule 0) :=
  validate (by unfold accepts; decide +kernel)
end Pair
end RSTT.FlatParameters.Derivation.AdjustedTransport
