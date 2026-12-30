import FlatParameters.PointedHomotopy
import FlatParameters.Contractions

/-! Compare a path chosen by contraction with the action on a path from a parameter type. Both computations use ap on reflexivity. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def centered (a b : Script) := piT a (path b)
def basedMap (a _e f g : Script) := lam a fun x => app f (app g x)
def factorType (n : Nat) := piT (U n) fun a => piT (U n) fun c => piT (U n) fun z =>
  piT (arr a c) fun g => piT (arr c z) fun f => piT a fun x =>
  piT (centered c (app g x)) fun u => piT a fun y => piT (path x y) fun p =>
    path (ap f (app u (app g y))) (ap (basedMap a c f g) p)

def selfType (n : Nat) := piT (U n) fun c => piT c fun x =>
  piT (centered c x) fun u => path (app u x) (refl x)

def selfBody (n : Nat) := lam (normalizeType n) fun k =>
  lam (U n) fun c => lam c fun x => lam (centered c x) fun u =>
    let w := bin (bin k c x) u x
    let r := normalized n c x u x
    let l := reversePath n (path x x) r (app u x) (app w (app u x))
    joinPath n (path x x) (app u x) r (refl x) l (app w (refl x))

def factorBody (n : Nat) := lam (selfType n) fun k =>
  lam (U n) fun a => lam (U n) fun c => lam (U n) fun z =>
  lam (arr a c) fun g => lam (arr c z) fun f => lam a fun x =>
  lam (centered c (app g x)) fun u => lam a fun y => lam (path x y) fun p =>
    let m := lam a fun w => lam (path x w) fun q =>
      path (ap f (app u (app g w))) (ap (basedMap a c f g) q)
    let t := app g x
    let base := ap (lam (path t t) (ap f)) (app (bin k c t) u)
    elim n a x m base y p

def constType (n : Nat) := piT (U n) fun c => piT (U n) fun z => piT z fun w =>
  piT c fun x => piT c fun y => piT (path x y) fun p =>
    path (ap (lam c fun _ => w) p) (refl w)
def constAction (n : Nat) := lam (U n) fun c => lam (U n) fun z => lam z fun w =>
  lam c fun x => lam c fun y => lam (path x y) fun p =>
    let m := lam c fun v => lam (path x v) fun q =>
      path (ap (lam c fun _ => w) q) (refl w)
    elim n c x m (refl (refl w)) y p
def selfInputs (n : Nat) := arr (normalizeType n) (selfType n)
def factorInputs (n : Nat) := arr (selfType n) (factorType n)
theorem selfBodyTyped : Every .empty (selfBody 0).read (selfInputs 0).read :=
  verified (t := selfBody 0) (a := selfInputs 0) 80 (by unfold derivable; decide +kernel)

theorem factorBodyTyped : Every .empty (factorBody 0).read (factorInputs 0).read :=
  verified (t := factorBody 0) (a := factorInputs 0) 80 (by unfold derivable; decide +kernel)

theorem constActionTyped : Every .empty (constAction 0).read (constType 0).read :=
  verified (t := constAction 0) (a := constType 0) 80 (by unfold derivable; decide +kernel)


def self := app (selfBody 0) (normalizePaths 0)
def factor := app (factorBody 0) self
theorem selfTyped : Every .empty self.read (selfType 0).read :=
  selfBodyTyped.app normalizePathsTyped
theorem factorTyped : Every .empty factor.read (factorType 0).read :=
  factorBodyTyped.app selfTyped

end Segment
end RSTT.FlatParameters.Derivation
