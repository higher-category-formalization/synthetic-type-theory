import FlatParameters.LineGrouping

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def gather (i p r s l j : Form) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form) :=
  k (passage i r s l j) fun a => k (GlueLift.pred i) fun o =>
    k (compareRule i r s o) fun c => k (sends i p l o) (body a c)
def collectedType := kinds all fun i p r s l j =>
  gather i p r s l j all fun _ _ _ => partialData i p r s l j
def collected := kinds lam fun i p r s l j =>
  gather i p r s l j lam fun a c m =>
  table i lam fun t d e h =>
    lam (inputs i r s l j t d) fun u => lam (inputs i r s l j t e) fun v =>
    lam (eachColumn i p t d e h) fun w =>
      let D := product i t d
      let E := product i t e
      let H := mapRow i t d h
      let z := three a t d u
      let g := three c D (fst (fst z)) (fst (snd (fst z)))
      let y := app (six m t d (fst (snd (snd u))) g e h) w
      let r' := Form.prod (output i r s l j E) (GlueLift.preserves i D H (app p D) (app p E))
      pair (label i p r s l j D E H) z (pair r' (three a t e v) y)
theorem collectedChecked : Every .empty (collected 0) (collectedType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
