import FlatParameters.VerticalInputs

/-! Compute both restrictions before applying the transport law. -/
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
theorem choiceBeta : Conv (rawChoice 19) (choice 19) := by
  refine .bind (.two onSegmentBeta (.refl _)) (.bind ?_ (.bind (.refl _) ?_))
  · exact .bind (.refl _) (.two (convWk (convWk onSegmentBeta)) (.refl _))
  · exact .two (.two (.refl _) (convWk (convWk (convWk onSegmentBeta)))) (.refl _)

def fullProjection := GlueLift.project i (mapTo i (projection i b x f g h) u) (free 19)
def directProjection := readLine i b A C H (free 19)
theorem projectionBeta : Conv (fullProjection 20) (directProjection 20) :=
  ((conversion _ _ 50).get (by decide +kernel)).down
theorem targetBeta : Conv (mapTo i (target i x g) u 19) (const i C 19) :=
  ((conversion _ _ 50).get (by decide +kernel)).down

theorem keepBeta : Conv (rawKeep 19) (keep 19) := by
  refine .bind (.bind (.refl _) (.two (convWk onSegmentBeta) (.refl _))) (.bind ?_ ?_)
  · exact .two (.two (.refl _) (convWk onSegmentBeta)) (.refl _)
  · exact .two (.two (.refl _) (convWk (convWk targetBeta))) (convWk projectionBeta)

def conclusion := all x fun z =>
  compare b e (app f z) (app g z) (app h z) (along i b d x f g h w z)
def witness := lam x fun _ => two prepared selectLine (app p u)
theorem complete : Every scope.env (witness 18) (conclusion 18) :=
  .lam (checkOpen (σ:=scope) (t:=.univ 1) (u:=x 18) (by unfold valid; decide +kernel))
    ((prepare.app (chooseRaw.conv choiceSorted choiceBeta)).app (keepRaw.conv keepSorted keepBeta))

end Open
end RSTT.FlatParameters.Derivation.VerticalTransport
