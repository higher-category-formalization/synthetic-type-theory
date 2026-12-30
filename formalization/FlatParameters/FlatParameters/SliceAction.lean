import FlatParameters.FactorCompose
import FlatParameters.FactorInduction
import FlatParameters.LocalTriangles

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

open Promotion.FixedSide
def fixedB (s p f : Script) := sig (boundary s p) fun z => path (fst z) f
def aim (s p f : Script) := fiberT s p (app p f)
def front (n : Nat) (s a p f : Script) := lam (fixedB s p f) fun w =>
  let z := fst w
  let g := fst (snd z)
  let l := app p (fst z)
  let x := app p g
  let u := reversePath n a l x (snd (snd z))
  pair (aim s p f) g (joinPath n a x l (app p f) u (ap p (snd w)))
def restore (n : Nat) (s a p f : Script) := lam (aim s p f) fun u =>
  let g := fst u
  let e := reversePath n a (app p g) (app p f) (snd u)
  pair (fixedB s p f) (sides s p f g e) (refl f)
def data (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script) :=
  b (U n) fun s => b (U n) fun a => b (arr s a) fun p => b s (k s a p)
def isInverse (n : Nat) := piT (U n) fun a => piT a fun x => piT a fun y =>
  piT (path x y) fun e => path (reversePath n a y x (reversePath n a x y e)) e
def inverseLaw (n : Nat) := lam (U n) fun a => lam a fun x => lam a fun y =>
  lam (path x y) fun e =>
    let m := lam a fun z => lam (path x z) fun u =>
      path (reversePath n a z x (reversePath n a x z u)) u
    elim n a x m (refl (refl x)) y e
theorem inverseLawTyped : Every .empty (inverseLaw 0).read (isInverse 0).read :=
  verified (t := inverseLaw 0) (a := isInverse 0) 80 (by unfold derivable; decide +kernel)



end Slice
end RSTT.FlatParameters.Derivation
