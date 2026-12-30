import FlatParameters.ConstantFocus

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose
open Segment

def requestAt (n : Nat) (a m Z b l d k e h s r : Script) :=
  let u := constantLine a Z
  request n a (triangle a m) (topFace a m e h) (Constant.diag a m d)
    (Segment.sections a u) (app u b) (Segment.point a u b)
    (Segment.simplex a m u) (Segment.restriction a m u b l d k) (app s b) r

def ready (a b e g s : Script) :=
  prod (piT a fun _ => path (app s b) (app s b))
    (piT a fun i => path (app s (fst (bin g i e))) (app s i))

def lineType (n : Nat) := preludeAt n piT fun a m Z b l d k e h c j s =>
  piT (access b (down a m) (start a m b l)) fun q =>
  piT (arr a (slice a m)) fun g =>
    let r := through n a m Z b l d k s q g
    arr (test a m Z b l d e h c j)
      (arr (requestAt n a m Z b l d k e h s r)
      (arr (ready a b e g s)
        (arr (select a m Z b l d k (lam a (app s))) (stationary a s))))
theorem lineSort : Every .empty (lineType 0).read (.univ 1) :=
  verified (t:=lineType 0) (a:=U 1) 80 (by unfold derivable; decide +kernel)

theorem readyBeta : Conv (focusType 0).read (lineType 0).read :=
  ((conversion _ _ 80).get (by decide +kernel)).down

theorem lineTyped : Every .empty focus.read (lineType 0).read :=
  focusTyped.conv lineSort readyBeta

end Constant
end RSTT.FlatParameters.Derivation
