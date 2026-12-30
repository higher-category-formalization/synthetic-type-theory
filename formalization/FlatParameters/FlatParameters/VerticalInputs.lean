import FlatParameters.VerticalSegment

/-! Read the chosen lift and the preservation witness on the same vertical line. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


namespace Open
open MarkedRows.Variables (valid checkOpen)
def onSegment := mapTo i gl u
def rawChoice := GlueLift.select i b onSegment (app m onSegment)
def rawKeep := GlueLift.preserves i onSegment (mapTo i (projection i b x f g h) u)
  (app m onSegment) (app m (mapTo i (target i x g) u))
def before := app l (app (GlueLift.lineAt i base gl) u)
def feed := app l onSegment
theorem ready : Every point.env (app d onSegment 19) (arr feed rawChoice 19) :=
  checkOpen (σ:=point) (by unfold valid; decide +kernel)
theorem original : Every point.env (app w u 19) (before 19) :=
  checkOpen (σ:=point) (by unfold valid; decide +kernel)
theorem feedSort : Every point.env (feed 19) (.univ 0) :=
  checkOpen (σ:=point) (by unfold valid; decide +kernel)
theorem chooseRaw : Every point.env (selectLine 19) (rawChoice 19) :=
  ready.app (original.conv feedSort (.two (.refl _) .beta))
theorem keepRaw : Every point.env (app p u 19) (rawKeep 19) :=
  checkOpen (σ:=point) (by unfold valid; decide +kernel)
theorem choiceSorted : Every point.env (choice 19) (.univ 0) :=
  checkOpen (σ:=point) (by unfold valid; decide +kernel)
theorem keepSorted : Every point.env (keep 19) (.univ 0) :=
  checkOpen (σ:=point) (by unfold valid; decide +kernel)
theorem onSegmentBeta : Conv (onSegment 19) (D 19) :=
  ((conversion _ _ 50).get (by decide +kernel)).down

end Open
end RSTT.FlatParameters.Derivation.VerticalTransport
