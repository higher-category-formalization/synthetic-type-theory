import FlatParameters.FiberComparison.DomainMaps
import FlatParameters.SegmentGraph

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def finalType (n : Nat) := lattice n piT fun a m b e l _ d k _ _ u x =>
  graphOf n a e (sections a u) (app u b) (point a u b)
    (simplex a m u) (actual a m u b l d k) x

def args (r : Script → Script → Script → Script → Script → Script → Script → Script) :=
  r (free 0) (free 1) (free 10) (free 2) (free 4) (free 6) (free 7)

theorem restBeta : Conv (args restriction 12).raw (args actual 12).raw :=
  .bind (.refl _) (.pack (.bind (.refl _) (.bind (.refl _) (.two .beta .beta)))
    (.refl _) (.pack (.bind (.refl _) (.two .beta .beta)) (.refl _) (.refl _)))

def lastBody (r : Script) :=
  graphOf 0 (free 0) (free 3) (sections (free 0) (free 10)) (app (free 10) (free 2))
    (point (free 0) (free 10) (free 2)) (simplex (free 0) (free 1) (free 10)) r (free 11)

theorem beta : Conv (obtainType 0).read (finalType 0).read := by
  have h : Conv (lastBody (args restriction) 12).raw (lastBody (args actual) 12).raw := by
    have q := convSub (s:=replaceAt 0 (args restriction 12).raw)
      (t:=replaceAt 0 (args actual 12).raw) (by
        intro i
        cases i with
        | zero => exact restBeta
        | succ i => exact .refl _)
      (lastBody (free 12) 13).raw
    exact q
  exact .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (
    .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) (
    .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) h)))))))))))

theorem finalChecked : Every .empty (finalType 0).read (.univ 1) :=
  verified (t:=finalType 0) (a:=U 1) 80 (by unfold derivable; decide +kernel)

theorem finalTyped : Every .empty obtainProof.read (finalType 0).read :=
  obtainTyped.conv finalChecked beta

end Segment
end RSTT.FlatParameters.Derivation
