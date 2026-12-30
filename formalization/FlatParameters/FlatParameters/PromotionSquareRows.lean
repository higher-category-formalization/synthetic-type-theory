import FlatParameters.PromotionDiagonalInputs

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def locationType := (arr I I) 7
def line (Γ : Env) (n : Nat) := ((context Γ n).bind (I 0)).bind locationType
def source := Realization.lineFamily (X 8) (A 8) (atLine 8)
def target := horizontal Y (free 6) (free 7)
theorem coordinates : Conv source (target 8) := by
  refine .trans .beta (.bind (.refl _) ?_)
  exact .trans (.two (.refl _) .beta) (.symm (.trans (.two .beta (.refl _)) .beta))
theorem rowBeta : Conv (.two .app Categories.lifts source) (TT.hasLocal target 8) :=
  .trans (.two (.refl _) coordinates) .beta

variable (Γ : Env) (n : Nat)
theorem alongTyped : Judges (line Γ n) (atLine 8) (X 8).power := by
  have l : Judges (line Γ n) (.var 0) ((I 8).fn (I 8)) := Judges.here (a:=locationType)
  have j : Judges (line Γ n) (.var 1) (I 8) := Judges.here.wk _
  have p := (((atPlane Γ n).wk (I 0)).wk locationType).wk (I 0)
  exact .lam (.basic .interval)
    ((p.app ((l.wkFn (I 0)).applyFn .here)).app (j.wk _))

theorem lineTyped : Judges (line Γ n) (target 8) LocalSelection.edge := by
  have l : Judges (line Γ n) (.var 0) ((I 8).fn (I 8)) := Judges.here (a:=locationType)
  have j : Judges (line Γ n) (.var 1) (I 8) := Judges.here.wk _
  have p := (((yTyped Γ n).wk (I 0)).wk locationType).wk (I 0)
  exact .lam (.basic .interval)
    ((p.app ((l.wkFn (I 0)).applyFn .here)).app (j.wk _))

theorem rowsTyped : Judges (context Γ n) (selected 6) (rows Y 6) := by
  have q : Judges (line Γ n) (W 8)
      (Display.sections (X 8).power Categories.lifts (powMap (X 8) (A 8))) :=
    ((atChoices Γ n).wk (I 0)).wk locationType
  have v := Display.sectionAt q (alongTyped Γ n)
  have l : Judges ((line Γ n).bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 95 (by decide +kernel)) (Extends.empty.bind _)
  have f := v.conv (l.inst (lineTyped Γ n)) rowBeta
  exact .lam (.basic .interval) (.lam (Judges.fn (.basic .interval) (.basic .interval)) f)

end RSTT.FlatParameters.Derivation.Promotion.Squares
