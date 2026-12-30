import FlatParameters.EdgeInnerContext

/-! The chosen vertex lies on the equality face by reduction of the first projection. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open GluingHorn (predProp)
theorem sideTyped (Γ : Env) : Judges (context Γ) (U' 2) (arr Y Z 2) := by
  have e : Judges (atLine Γ) (.one .refl (.basic .hi)) (vertex 4) :=
    (Judges.refl (.basic .hi)).conv (vertexTyped Γ) (.symm (.trans .beta (.two .fst (.refl _))))
  have v : Judges (atLine Γ) (including 4) (F 4) := .pack (faceTyped Γ) (topTyped Γ) e
  have w := (Judges.here (Γ:=context Γ) (a:=Y 2)).wk (I 3)
  have t := w.app v
  exact .lam (yTyped Γ) (.lam (.basic .interval) (t.conv (valTyped Γ) (.two (.refl _) .fst)))

theorem rightSorted (Γ : Env) : Judges (context Γ) (rightTest 2) (.univ 0) :=
  invertibleTyped (tsxTyped Γ) (ttxTyped Γ)
    ((taxTyped Γ).conv ((tsxTyped Γ).fn (ttxTyped Γ))
      (.bind (.refl _) (.bind (.refl _) (.symm .beta))))
theorem premiseSorted (Γ : Env) : Judges (context Γ) (premise 2) (.univ 0) :=
  invertibleTyped (hsxTyped Γ) (htxTyped Γ)
    ((haxTyped Γ).conv ((hsxTyped Γ).fn (htxTyped Γ))
      (.bind (.refl _) (.bind (.refl _) (.symm .beta))))

theorem setRTyped (Γ : Env) : Judges (context Γ) (setR 2) (predProp T R 2) :=
  (rRawTyped Γ).conv (rSortTyped Γ) ((conversion _ _ 50).get (by decide +kernel)).down
theorem setQTyped (Γ : Env) : Judges (context Γ) (setQ 2) (predProp T Q 2) :=
  (qRawTyped Γ).conv (qSortTyped Γ) ((conversion _ _ 50).get (by decide +kernel)).down

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
