import FlatParameters.Glue36Recover

/-! Carry a compatible fiber section along a change of the input edge. The slot is an arbitrary dependent operation on that edge. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Restore
open GlueLift (recover markedOver)
def opAt (i f h d q g : Form) := all i fun j => all (app d j) fun x =>
  arr (app q j) (Form.fiber (app f j) (app h j) (two g j x))
def kept (i f h q p g c t : Form) :=
  let y := GlueLift.project i g t
  let u := lam i fun j => two c j (app t j)
  recover i (RelativeGluing.over i f h y) q (markedOver i f h p y) u
def data (k : Disjunction.Binder)
    (t : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (arrow i) fun f => k (arrow i) fun z =>
  k (familyMap i f z) fun h => k (arrow i) fun d => k (arrow i) fun q =>
  k (arr (rows i f) (U 0)) fun p => k (familyMap i d z) fun g =>
  k (opAt i f h d q g) fun c => k (familyMap i f d) fun r =>
  k (all (rows i f) fun y => arr (app p y) (kept i f h q p g c (GlueLift.project i r y))) fun w =>
  k (rows i d) (t i b f z h d q p g c r w)
def replaced (i b f p q r t : Form) := arr (app q b)
  (Form.sum (rows i f) fun y => Form.prod (app p y) (eq (GlueLift.project i r y) t))
def rule := data all fun i b f _ h _ q p g c r _ t =>
  arr (replaced i b f p q r t) (arr (app q b) (kept i f h q p g c t))
def proof := data lam fun i b f _ h d q p g c r w t =>
  lam (replaced i b f p q r t) fun v => lam (app q b) fun e =>
    let z := app v e
    let y := fst z
    let l := lam (rows i d) (kept i f h q p g c)
    carry 0 (rows i d) l (GlueLift.project i r y) (two w y (fst (snd z))) t (snd (snd z))
theorem proofChecked : Every .empty (proof 0) (rule 0) :=
  validate (by unfold accepts; decide +kernel)
end Restore

end RSTT.FlatParameters.Derivation.Glue36
