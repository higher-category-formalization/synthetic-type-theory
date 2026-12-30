import FlatParameters.EdgeArrows

/-! Transport the mark in the lower left corner along uniqueness of order proofs. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open Matching (liftOrderType transportType chosen values)
def corner (d : Frame) (r a x : Form) (k : Disjunction.Binder)
    (body : Form → Form → Frame → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k transportType fun b => k (liftOrderType b) fun see =>
  k (terms d a x) fun z =>
    let o := Horn.ord d.m d.b d.b
    let t := lam o fun p => fst (app z (Horn.atPoint d.i d.m d.b d.b p))
    let m := lam o fun p =>
      app (snd (app z (Horn.atPoint d.i d.m d.b d.b p))) (refl d.b)
    let g := values d.i (slice d.i (Matching.diag d r) z)
    let v := lam (eq (app t (app r d.b)) (two x d.b d.b)) (pair (pointed d a x) g)
    body b see d r a x o t m v z

def cornerTerm (d : Frame) (r a x : Form) := corner d r a x lam fun _ see d r a x o t m v _ =>
  let k := six see o (two a d.b d.b) t (two x d.b d.b) m (app d.v d.b)
  let l := two k (app r d.b) (chosen d r)
  two l (pointed d a x) v
def cornerRaw (d : Frame) (r a x : Form) := corner d r a x all fun b _ d r a x _ t m v _ =>
  let i := app d.v d.b
  let j := app r d.b
  eq (app v (six b (two a d.b d.b) (app t j) (app t i) (two x d.b d.b)
    (ap t (chosen d r)) (app m i))) (app v (app m j))
open Matching (model self fam sec transportBody applyOrder plug)
open ShortEdges (actual)
def cornerHere := cornerTerm actual same A X 2
def rawCorner := cornerRaw actual same A X 2
theorem cornerChecked (Γ : Env) : Judges (env Γ) cornerHere rawCorner :=
  checkedHere (x:=cornerTerm model self fam sec 8) (t:=cornerRaw model self fam sec 8)
    Γ (by unfold valid; decide +kernel)
def secondOp := evaluate cornerHere (transportBody 0) (applyOrder 0)
def secondRaw := plug (plug rawCorner (transportBody 0)) (applyOrder 0)
theorem secondReady (Γ : Env) : Judges (env Γ) secondOp secondRaw :=
  ((cornerChecked Γ).app (Matching.transportChecked.closed 0 (env Γ))).app
    (Matching.applyOrderTyped.closed 0 (env Γ))
theorem secondBeta : Conv secondRaw (Matching.commutes Y v w j q) :=
  ((conversion _ _ 90).get (by decide +kernel)).down

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
