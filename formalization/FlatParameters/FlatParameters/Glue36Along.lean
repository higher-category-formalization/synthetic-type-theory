import FlatParameters.Glue36Markings

/-! Compare transports along pointwise equal lines, allowing both endpoint paths to change. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open Markings (curves ends)

def moves (i b e a : Form) := all (curves i) fun l => arr (app a (app l b)) (app a (app l e))
def move (i b e a w x y l p q z : Form) :=
  let u := carry 0 i a x z (app l b) p
  carry 0 i a (app l e) (two w l u) y q
def changes (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.isSet i) fun s =>
  k (arr i (U 0)) fun a => k (moves i b e a) fun w =>
  k i fun x => k i fun y => k (curves i) fun l =>
  ends k b e x y l fun p q => k (app a x) (f i b e s a w x y l p q)
def compareAt (i b e a w x y l p q z : Form) :=
  lam (curves i) fun t => ends lam b e x y t fun m n =>
    eq (move i b e a w x y l p q z) (move i b e a w x y t m n z)
def compares := changes all fun i b e _ a w x y l p q z =>
  all (curves i) fun t => arr (all i fun j => eq (app t j) (app l j))
    (Markings.each b e x y (compareAt i b e a w x y l p q z) t)
def fromRefl := changes all fun i b e _ a w x y l p q z =>
  three (compareAt i b e a w x y l p q z) l p q
def same := changes lam fun i b e _ a w x y l p q z =>
  refl (move i b e a w x y l p q z)
def change := lam Markings.rule fun k => lam fromRefl fun r =>
  changes lam fun i b e s a w x y l p q z =>
    let m := compareAt i b e a w x y l p q z
    let h := six (six r i b e s a w) x y l p q z
    five (six k i b e s x y) l p q m h
theorem sameChecked : Every .empty (same 0) (fromRefl 0) :=
  validate (by unfold accepts; decide +kernel)
theorem changeChecked : Every .empty (change 0) (arr Markings.rule (arr fromRefl compares) 0) :=
  validate (by unfold accepts; decide +kernel)
def compareOp := evaluate (change 0) Markings.op (same 0)
theorem compareReady : Every .empty compareOp (compares 0) :=
  (changeChecked.app Markings.ready).app sameChecked

end RSTT.FlatParameters.Derivation.Glue36
