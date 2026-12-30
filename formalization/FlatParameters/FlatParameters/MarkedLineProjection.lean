import FlatParameters.MarkedLineGraph

/-! Read the projection law in the comparison telescope for the glued family. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

namespace Variables

def inputProj := projScope.bind (input 14)
def rawTarget (v : Form) :=
  let u := projections i v
  projects i m (mapTo i f u) (mapTo i g u) (mapTo i h u) (GlueLift.zeros i b (ordinate i v))
def rawProj := all input rawTarget
def prepared := arr (supplied n) (arr (app l (restricted n)) (rawTarget n))
theorem prepareProj : Every inputProj.env (pre n 15) (prepared 15) :=
  checkOpen (σ:=inputProj) (by unfold valid; decide +kernel)
theorem selectedProj : Every inputProj.env (app selection n 15) (supplied n 15) :=
  checkOpen (σ:=inputProj) (by unfold valid; decide +kernel)

def comparedGoal := app l (app (GlueLift.lineAt i base gluing) n)
theorem beforeCompared : Every inputProj.env (app compare n 15) (comparedGoal 15) :=
  checkOpen (σ:=inputProj) (by unfold valid; decide +kernel)
theorem comparedSort : Every inputProj.env (app l (restricted n) 15) (.univ 0) :=
  checkOpen (σ:=inputProj) (by unfold valid; decide +kernel)
theorem comparedBeta : Conv (comparedGoal 15) (app l (restricted n) 15) :=
  ((conversion _ _ 80).get (by decide +kernel)).down
theorem comparedProj : Every inputProj.env (app compare n 15) (app l (restricted n) 15) :=
  beforeCompared.conv comparedSort comparedBeta
theorem rawProjReady : Every projScope.env (projectsOn 14) (rawProj 14) :=
  .lam (checkOpen (σ:=projScope) (t:=.univ 1) (u:=input 14) (by unfold valid; decide +kernel))
    ((prepareProj.app selectedProj).app comparedProj)

theorem projectionSort : Every projScope.env (projectsTo 14) (.univ 1) :=
  checkOpen (σ:=projScope) (by unfold valid; decide +kernel)

theorem projectionBeta : Conv (rawProj 14) (projectsTo 14) := by
  refine .bind (.refl _) (.bind ?_ (.bind (.two (.two (.refl _) ?_) (.refl _)) ?_))
  · refine .bind (.refl _) (.trans ?_ (.symm (.trans .beta .beta)))
    exact .bind (.trans .beta (.two (.refl _) .beta))
      (.bind (.trans .beta (.two .beta (.refl _)))
        (.bind (.trans .beta (.two (.refl _) .beta))
          (.two (.two (.trans .beta (.two (.refl _) .beta)) (.refl _)) (.refl _))))
  · refine .bind (.refl _) (.trans ?_ (.symm .beta))
    exact .bind (.trans .beta (.two (.refl _) .beta))
      (.bind (.trans .beta (.two .beta (.refl _)))
        (.bind (.trans .beta (.two (.refl _) .beta))
          (.two (.two (.trans .beta (.two (.refl _) .beta)) (.refl _)) (.refl _))))
  · exact .two (.two (.refl _) (.bind (.refl _) (.trans (.two (.refl _) .beta)
      (.symm .beta)))) (.symm (.bind (.refl _) (.trans (.two .beta (.refl _)) (.trans
        (.two .beta (.refl _)) .beta))))
theorem projOK : Every projScope.env (projectsOn 14) (projectsTo 14) :=
  rawProjReady.conv projectionSort projectionBeta
end Variables


end RSTT.FlatParameters.Derivation.MarkedRows
