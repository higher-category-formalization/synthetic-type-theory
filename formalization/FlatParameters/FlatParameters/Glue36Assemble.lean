import FlatParameters.Glue36LiftSlot

/-! Assemble the compatible fiber paths into a marked edge. The specified input edge is retained up to the ordinary function eta path. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Slot
open RelativeGluing (over)
open GlueLift (recover markedOver)
def slots (i f h z q u y : Form) :=
  all i fun j => existsAt (app f j) (app h j) (app z j) (app y j) (app q j) (app u j)
def sectionType (i f h z q u p : Form) :=
  recover i (over i f h z) q (markedOver i f h p z) u
def inputs (k : Disjunction.Binder)
    (t : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (arrow i) fun f => k (arrow i) fun g =>
  k (familyMap i f g) fun h => k (rows i g) fun z => k (arrow i) fun q =>
  k (GlueLift.gated i (over i f h z) q) fun u =>
  k (arr (rows i f) (U 0)) fun p => k (rows i f) fun y => k (app p y) fun e =>
  k (slots i f h z q u y) (t i f g h z q u p y e)
def assemble := inputs all fun i f _ h z q u p _ _ _ => sectionType i f h z q u p
def collect := inputs lam fun i f _ h z q u p y e w =>
  let v := lam i fun j =>
    pair (Form.fiber (app f j) (app h j) (app z j)) (app y j) (fst (app w j))
  let goal := all i fun j => all (app q j) fun a => eq (two u j a) (app v j)
  let paths := lam i fun j => snd (app w j)
  let yy := lam i fun j => app y j
  let mark := carry 0 (rows i f) p y e yy (back 0 (rows i f) yy y (unary .eta y))
  pair (sectionType i f h z q u p) v (pair (Form.prod (app p yy) goal) mark paths)
theorem collectChecked : Every .empty (collect 0) (assemble 0) :=
  validate (by unfold accepts; decide +kernel)
end Slot

end RSTT.FlatParameters.Derivation.Glue36
