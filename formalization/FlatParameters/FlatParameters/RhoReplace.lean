import FlatParameters.RhoCorner

/-! Change the corner transport of a boundary while keeping both sections fixed. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Pullback

def matchingData (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U 0) fun s => bind (U 0) fun t => bind (U 0) fun x =>
  bind (arr s x) fun k => bind (arr s x) fun k' => bind (arr t x) fun r =>
  bind (hom s k' k) (body s t x k k' r)
def matched (s t k r : Script) := sig s fun u => sig t fun v => path (app k u) (app r v)
def replaceCorner (s t x k k' r p : Script) := lam (matched s t k r) fun w =>
  let u := fst w
  let v := fst (snd w)
  pair (matched s t k' r) u
    (pair (sig t fun z => path (app k' u) (app r z)) v
      (app (Actual.pre 0 x (app k' u) (app k u) (app p u) (app r v)) (snd (snd w))))
def cornerClaim := matchingData piT fun s t x k k' r p =>
  eqv (matched s t k r) (matched s t k' r) (replaceCorner s t x k k' r p)
def cornerStep := lam (Actual.preType 0) fun move => lam (Actual.alongAll 0) fun total =>
  matchingData lam fun s t x k k' r p =>
    let d := fun l u => lam t fun v => path (app l u) (app r v)
    let m := fun l => lam s fun u => full t (d l u)
    let j := fun u => lam t fun v => Actual.pre 0 x (app k' u) (app k u) (app p u) (app r v)
    let h := lam s fun u => totalAct t (d k u) (d k' u) (j u)
    let e := lam s fun u => act total t (d k u) (d k' u) (j u)
      (lam t fun v => act move x (app k' u) (app k u) (app p u) (app r v))
    act total s (m k) (m k') h e
def cornerArgs := arr (Actual.preType 0) (arr (Actual.alongAll 0) cornerClaim)
theorem cornerChecked : Every .empty cornerStep.read cornerArgs.read :=
  verified (t := cornerStep) (a := cornerArgs) 110 (by unfold derivable; decide +kernel)
def corner := evaluate cornerStep.read (Actual.prepend 0) (Actual.totalize 0).read
theorem cornerReady (Γ : Env) : Judges Γ corner cornerClaim.read :=
  ((cornerChecked.closed 0 Γ).app (Actual.prependTyped0 Γ)).app (Actual.totalize0.closed 0 Γ)

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
