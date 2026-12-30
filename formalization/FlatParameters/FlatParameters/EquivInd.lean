import FlatParameters.Script
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script
def indEquivType (i : Nat) := piT (U i) fun a =>
  piT (piT (U i) fun b => arr (arr a b) (U i)) fun c =>
  arr (app (app c a) (idF a)) (piT (U i) fun b => piT (equiv a b) fun e =>
    app (app c b) (fst e))

def indEquiv (i : Nat) := lam (U i) fun a =>
  lam (piT (U i) fun b => arr (arr a b) (U i)) fun c =>
  lam (app (app c a) (idF a)) fun d =>
  lam (U i) fun b => lam (equiv a b) fun e =>
  let center := fst (app (ua a b) e)
  let image := fun x p => app (fun n => Code.pathMapAt i (a n) (x n)) p
  let onPath := fun x p => app (app c x) (fst (image x p))
  let m := lam (U i) fun x => lam (path a x) (onPath x)
  let b₀ := asT d (app (app m a) (refl a))
  let q := elim i (U i) a m b₀ b (fst center)
  let t := image b (fst center)
  let r := lam (equiv a b) fun f => lam (path t f) fun _ => app (app c b) (fst f)
  elim i (equiv a b) t r (asT q (app (app r t) (refl t))) e (snd center)

theorem indEquivTyped :
    Every .empty (indEquiv 0).read (indEquivType 0).read :=
  verified (t := indEquiv 0) (a := indEquivType 0) 80 (by unfold derivable; decide +kernel)
end RSTT.FlatParameters.Derivation
