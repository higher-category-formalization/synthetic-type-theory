import FlatParameters.ConstantPaths
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace PointedRezk
open Script Sorting


def piType (i : Nat) := piT (U i) fun t => piT (U i) fun a =>
  piT (arr a (U i)) fun p => arr (piT a fun x => localType t (app p x))
    (contractMaps t (piT a (app p)))

def atArg (t b f v : Script) := ap (lam (arr t b) fun m => app m v) f

def piBody (i : Nat) := lam (extType i) fun ext =>
  lam (U i) fun t => lam (U i) fun a => lam (arr a (U i)) fun p =>
  lam (piT a fun x => localType t (app p x)) fun k =>
    let e := piT a (app p)
    lam (arr t e) fun w =>
      let c := fun x => fst (bin k x (lam t fun v => bin w v x))
      let b := lam a fun x => fst (c x)
      let m := app (con t e) b
      let h := lam t fun v =>
        app (bin (bin ext a p) b (app w v)) (lam a fun x =>
          atArg t (app p x) (snd (c x)) v)
      pair (fiberT e (con t e) w) b (app (bin (bin ext t (lam t fun _ => e)) m w) h)
def piInputs (i : Nat) := arr (extType i) (piType i)
theorem piBodyTyped :
    Every .empty (piBody 0).read (piInputs 0).read :=
  verified (t := piBody 0) (a := piInputs 0) 80 (by unfold derivable; decide +kernel)

def piProof := app (piBody 0) extProof
theorem piTyped : Every .empty piProof.read (piType 0).read :=
  piBodyTyped.app funext

end PointedRezk
end RSTT.FlatParameters.Derivation
