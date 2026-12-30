import FlatParameters.DiagramJoin
import FlatParameters.MarkedGraph

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

def cornerType (n : Nat) := piT (U n) fun a => piT (U n) fun t =>
  piT (arr a t) fun d => piT (arr a t) fun f => piT a fun b =>
  arr (path (app d b) (app f b))
    (piT (U n) fun z => piT (arr t z) fun u => piT (arr a z) fun l =>
      piT (arr a z) fun p => piT z fun x =>
        arr (Inverses.agree a d u l) (arr (Inverses.agree a f u p)
          (arr (path (app p b) x) (path (app l b) x))))
def corner (n : Nat) := lam (U n) fun a => lam (U n) fun t =>
  lam (arr a t) fun d => lam (arr a t) fun f => lam a fun b =>
  lam (path (app d b) (app f b)) fun β =>
  lam (U n) fun z => lam (arr t z) fun u => lam (arr a z) fun l =>
  lam (arr a z) fun p => lam z fun x =>
  lam (Inverses.agree a d u l) fun q => lam (Inverses.agree a f u p) fun h =>
  lam (path (app p b) x) fun w =>
    let j := app u (app d b)
    let k := app u (app f b)
    let α := joinPath n z k (app p b) x (app h b) w
    let γ := joinPath n z j k x (ap u β) α
    joinPath n z (app l b) j x (reversePath n z j (app l b) (app q b)) γ

def meetType (n : Nat) := piT (U n) fun z => piT z fun x => piT z fun y => piT z fun w =>
  arr (path x w) (arr (path y w) (path x y))
def meetAt (n : Nat) := lam (U n) fun z => lam z fun x => lam z fun y => lam z fun w =>
  lam (path x w) fun p => lam (path y w) fun q => joinPath n z x w y p (reversePath n z y w q)

theorem cornerTyped : Every .empty (corner 0).read (cornerType 0).read :=
  verified (t := corner 0) (a := cornerType 0) 80 (by unfold derivable; decide +kernel)

theorem meetAtTyped : Every .empty (meetAt 0).read (meetType 0).read :=
  verified (t := meetAt 0) (a := meetType 0) 80 (by unfold derivable; decide +kernel)



end Loops
end RSTT.FlatParameters.Derivation
