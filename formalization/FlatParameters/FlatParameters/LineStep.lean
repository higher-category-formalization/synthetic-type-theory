import FlatParameters.LineBridge

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def tests (i b e p r s l j : Form) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun t => k (arr i (arrow t)) fun d => k (arr i (arrow t)) fun f =>
  k (transformation i t d f) fun h =>
  k (inputs i r s l j t d) fun u => k (inputs i r s l j t f) fun v =>
  k (eachColumn i p t d f h) fun m =>
  k (endMap (product i t d) (product i t f) (mapRow i t d h) b) fun x =>
  k (endMap (product i t d) (product i t f) (mapRow i t d h) e) (body t d f h u v m x)
def step (i b e p r s l j : Form) :=
  tests i b e p r s l j all fun t d f h _ _ _ _ _ =>
    acts i (product i t d) (product i t f) (mapRow i t d h)
def rules (k : Disjunction.Binder) (i b e p r s l j : Form)
    (u : Form → Form → Form → Form → Form) :=
  k (passage i r s l j) fun a => k (GlueLift.pred i) fun o =>
    k (compareRule i r s o) fun c => k (sends i p l o) fun m =>
      k (bridge i b e p r s l j) (u a c m)
def stepType := args all fun i b e p r s l j =>
  rules all i b e p r s l j fun _ _ _ _ => step i b e p r s l j
def stepBody := args lam fun i b e p r s l j =>
  rules lam i b e p r s l j fun a c m q =>
  tests i b e p r s l j lam fun t d f h u v w x y =>
    let D := product i t d
    let E := product i t f
    let z := three a t d u
    let g := three c D (fst (fst z)) (fst (snd (fst z)))
    let p' := app (six m t d (fst (snd (snd u))) g f h) w
    two (six q D E (mapRow i t d h) p' z (three a t f v)) x y
theorem stepBodyChecked : Every .empty (stepBody 0) (stepType 0) :=
  validate (by unfold accepts; decide +kernel)



end RSTT.FlatParameters.Derivation.ProductLine
