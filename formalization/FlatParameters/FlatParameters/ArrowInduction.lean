import FlatParameters.FamilyEndpoints

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace ArrowIdentity
open Script
open SmallPower (call run apply5)
def inductionType := piT (U 0) fun a =>
  piT (piT (U 0) fun b => arr (arr a b) (U 1)) fun c =>
  arr (app (app c a) (idF a)) (piT (U 0) fun b => piT (equiv a b) fun e =>
    app (app c b) (fst e))

def inductionOp := lam (U 0) fun a =>
  lam (piT (U 0) fun b => arr (arr a b) (U 1)) fun c =>
  lam (app (app c a) (idF a)) fun d =>
  lam (U 0) fun b => lam (equiv a b) fun e =>
  let center := fst (app (ua a b) e)
  let image := fun x p => app (fun n => Code.pathMapAt 0 (a n) (x n)) p
  let onPath := fun x p => app (app c x) (fst (image x p))
  let m := lam (U 0) fun x => lam (path a x) (onPath x)
  let b₀ := asT d (app (app m a) (refl a))
  let q := elim 1 (U 0) a m b₀ b (fst center)
  let t := image b (fst center)
  let r := lam (equiv a b) fun f => lam (path t f) fun _ => app (app c b) (fst f)
  elim 1 (equiv a b) t r (asT q (app (app r t) (refl t))) e (snd center)


theorem inductionOpChecked : Every .empty inductionOp.read inductionType.read :=
  verified (t := inductionOp) (a := inductionType) 80 (by unfold derivable; decide +kernel)



end ArrowIdentity
end RSTT.FlatParameters.Derivation
