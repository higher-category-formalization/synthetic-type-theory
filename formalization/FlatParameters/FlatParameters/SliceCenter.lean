import FlatParameters.SliceAction

/-! Both triangles on displayed pairs with a reflexive identification of first sides. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

def here (n : Nat) (s a p f g e : Script) :=
  let z := pair (aim s p f) g e
  path (app (front n s a p f) (app (restore n s a p f) z)) z
def rightPointType (n : Nat) := data n piT fun s a p f =>
  piT s fun g => piT (paths p g f) (here n s a p f g)
def rightPoint (n : Nat) := lam (isInverse n) fun k =>
  data n lam fun s a p f => lam s fun g => lam (paths p g f) fun e =>
    ap (lam (paths p g f) (pair (aim s p f) g)) (bin (bin k a (app p g)) (app p f) e)
def rightArgs (n : Nat) := arr (isInverse n) (rightPointType n)
theorem rightPointTyped : Every .empty (rightPoint 0).read (rightArgs 0).read :=
  verified (t := rightPoint 0) (a := rightArgs 0) 80 (by unfold derivable; decide +kernel)

def there (n : Nat) (s a p f z : Script) :=
  path (app (restore n s a p f) (app (front n s a p f) z)) z
def atEqualType (n : Nat) := data n piT fun s a p f => piT s fun g =>
  piT (paths p f g) fun e =>
    there n s a p f (pair (fixedB s p f) (sides s p f g e) (refl f))
def atEqual (n : Nat) := lam (isInverse n) fun k =>
  data n lam fun s a p f => lam s fun g => lam (paths p f g) fun e =>
    let build := lam (paths p f g) fun h =>
      pair (fixedB s p f) (sides s p f g h) (refl f)
    ap build (bin (bin k a (app p f)) (app p g) e)
def equalArgs (n : Nat) := arr (isInverse n) (atEqualType n)
theorem atEqualTyped : Every .empty (atEqual 0).read (equalArgs 0).read :=
  verified (t := atEqual 0) (a := equalArgs 0) 80 (by unfold derivable; decide +kernel)



def atRight := app (rightPoint 0) (inverseLaw 0)
def atLeft := app (atEqual 0) (inverseLaw 0)
theorem atRightTyped : Every .empty atRight.read (rightPointType 0).read :=
  rightPointTyped.app inverseLawTyped
theorem atLeftTyped : Every .empty atLeft.read (atEqualType 0).read :=
  atEqualTyped.app inverseLawTyped
end Slice
end RSTT.FlatParameters.Derivation
