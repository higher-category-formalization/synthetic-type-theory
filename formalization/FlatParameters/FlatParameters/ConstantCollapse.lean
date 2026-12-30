import FlatParameters.ConstantOther

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def stationary (a l : Script) := piT a fun i => piT a fun j => path (app l i) (app l j)
def collapseType (n : Nat) := Inverses.shapes n piT fun a t c e f d h z =>
  arr (Inverses.diagrams a t c e f d h z) (piT z fun x => piT z fun y => piT (arr a z) fun l =>
    arr (Inverses.closedFace a t e d z l x)
    (arr (Inverses.closedFace a t f d z l y) (stationary a l)))

def collapse (n : Nat) := Inverses.shapes n lam fun a t c e f d h z =>
  lam (Inverses.diagrams a t c e f d h z) fun test =>
  lam z fun x => lam z fun y => lam (arr a z) fun l =>
  lam (Inverses.closedFace a t e d z l x) fun q => lam (Inverses.closedFace a t f d z l y) fun r =>
    let u := fst q
    let v := fst r
    let shared := lam a fun j =>
      let w := app v (app f j)
      let p := app (fst (snd q)) j
      let m := app (fst (snd r)) j
      joinPath n z (app u (app e j)) (app l j) w p (reversePath n z w (app l j) m)
    let all := bin (app (bin (bin test u v) (lam c fun _ => x) (lam c fun _ => y))
      shared) (snd (snd q)) (snd (snd r))
    lam a fun i => lam a fun j =>
      let p := app u (app e i)
      let w := app u (app e j)
      let along := joinPath n z p w (app l j) (bin all (app e i) (app e j)) (app (fst (snd q)) j)
      joinPath n z (app l i) p (app l j) (reversePath n z p (app l i) (app (fst (snd q)) i)) along
theorem collapseTyped : Every .empty (collapse 0).read (collapseType 0).read :=
  verified (t := collapse 0) (a := collapseType 0) 80 (by unfold derivable; decide +kernel)

end Constant
end RSTT.FlatParameters.Derivation
