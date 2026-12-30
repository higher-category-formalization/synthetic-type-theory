import FlatParameters.LoopCombine

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def visible (n : Nat) := Loops.output n actual
def rest (R : Script → Script → Script → Script → Script → Script → Script → Script) :=
  R (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6)
def here (r : Script) :=
  let a := free 0
  let m := free 1
  let u := free 2
  let b := free 3
  Inverses.tests 0 a (free 13) (free 14) (free 15) (free 16) (free 10)
    (Segment.sections a u) (app u b) (Segment.point a u b)
    (simplex a m u) r (free 8)

theorem restConv : Conv (rest restriction 20).raw (rest actual 20).raw :=
  .bind (.refl _) (.pack (.bind (.refl _) (.bind (.refl _) (.two .beta .beta)))
    (.refl _) (.pack (.bind (.refl _) (.two .beta .beta)) (.refl _) (.refl _)))

theorem loopBeta : Conv (combinedType 0).read (visible 0).read := by
  have q := convSub (s:=replaceAt 0 (rest restriction 20).raw)
    (t:=replaceAt 0 (rest actual 20).raw) (by
      intro i
      cases i with
      | zero => exact restConv
      | succ i => exact .refl _)
    (here (free 20) 21).raw
  iterate 20 apply Conv.bind (Conv.refl _)
  exact q

theorem loopSort : Every .empty (visible 0).read (.univ 1) :=
  verified (t:=visible 0) (a:=U 1) 80 (by unfold derivable; decide +kernel)

theorem visibleTyped : Every .empty combined.read (visible 0).read :=
  combinedTyped.conv loopSort loopBeta

end Loops
end RSTT.FlatParameters.Derivation
