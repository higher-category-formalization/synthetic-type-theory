import FlatParameters.Glue36Assemble

/-! The lower edge specifies the first projections of a compatible section of the fibers. Its marking is retained by function eta. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Recover
open GlueLift (recover markedOver pullBack zeros)
open RelativeGluing (over)
def side (i a b : Form) := lam i fun j => two a j b
def row (i a k : Form) := lam i fun j => two a j (app k j)
def shifts (i e a : Form) := all i fun j => shiftType i e (app a j)
def climbs (i b a : Form) := all i fun j => Seam.rising i b (app a j)
def accord (i b a f g : Form) :=
  all i fun j => compatible b (app a j) (app f j) (app g j)
def origin (i b a r : Form) :=
  all i fun j => all (two a j b) fun z => eq (three r j b z) z
def passage (i b a f g r : Form) :=
  all i fun j => all i fun k => all (two a j b) fun z => eq (two f j z) (three g j k (three r j k z))
def data (l : Disjunction.Binder)
    (t : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  l (U 0) fun i => l i fun b => l i fun e => l (Relative.isSet i) fun s =>
  l (arr i (arrow i)) fun a => l (familyMap i (side i a b) (side i a e)) fun f =>
  l (shifts i e a) fun g => l (accord i b a f g) fun c =>
  l (climbs i b a) fun r => l (origin i b a r) fun u =>
  l (passage i b a f g r) fun v => l (arr i i) (t i b e s a f g c r u v)
def action (i g k t : Form) := lam i fun j => three g j (app k j) (app t j)
def pieces (i b a f g c k t : Form) := lam i fun j =>
  seam i b (app a j) (app f j) (app g j) (app c j) (app k j) (app t j)
def conclusion (i b a f g c k p t : Form) :=
  let y := action i g k t
  let d := side i a b
  recover i (over i d f y) (zeros i b k) (markedOver i d f p y) (pieces i b a f g c k t)
def rule := data all fun i b _ _ a f g c r _ _ k =>
  let d := side i a b
  all (arr (rows i d) (U 0)) fun p =>
  all (rows i d) fun y => arr (app p y) (conclusion i b a f g c k p (action i r k y))
def proof := lam Slot.rule fun h => lam Slot.assemble fun collect =>
  data lam fun i b e s a f g c r u v k =>
  let d := side i a b
  lam (arr (rows i d) (U 0)) fun p =>
  lam (rows i d) fun y => lam (app p y) fun w =>
    let t := action i r k y
    let z := action i g k t
    let paths := lam i fun j =>
      let α := six h i b e s (app a j) (app f j)
      let β := six α (app g j) (app c j) (app r j) (app y j)
        (two u j (app y j)) (lam i fun l => three v j l (app y j))
      app β (app k j)
    let allPaths := six collect i d (side i a e) f z (zeros i b k)
    five allPaths (pieces i b a f g c k t) p y w paths
def args := arr Slot.rule (arr Slot.assemble rule)
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (proof 0) Slot.op (Slot.collect 0)
theorem ready : Every .empty op (rule 0) := (proofChecked.app Slot.ready).app Slot.collectChecked
end Recover

end RSTT.FlatParameters.Derivation.Glue36
