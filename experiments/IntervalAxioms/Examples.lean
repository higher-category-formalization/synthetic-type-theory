import FlatParameters.AllTriangles

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.Triangle
set_option maxRecDepth 24000
variable {Γ : Env} {x h v : Expr}

example : Judges Γ ordering (Expr.fn (.basic .interval) (.fn (.basic .interval) (TT.simplex 0))) :=
  orderingTyped Γ

example : Judges Γ retraction (.bind .pi (TT.simplex 0)
    (.two .ident (.var 0) (evaluate ordering (.one .fst (.var 0))
      (.one .fst (.one .snd (.var 0)))))) := retractionTyped Γ

example (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hv : Judges Γ v (Categories.inner x h)) :
    Judges Γ (promote x h v) (allTriangles x h hornTest) :=
  promoteTyped hx hh hv

example (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0))) :
    Judges Γ (comparison x h) (equivType (Categories.inner x h)
      (.bind .pi ((TT.simplex 0).fn x)
        (.two .app (hornTest.wk 0) (after (TT.simplex 0) (h.wk 0) (.var 0))))) :=
  comparisonTyped hx hh

example (s : Sub) : sub s (comparison x h) = comparison (sub s x) (sub s h) :=
  sub_comparison _ _ _

example : Judges Γ universal (Triangle.inner TT.cat TT.objects) := universalTyped Γ

example : Judges Γ decode (conditions TT.cat TT.objects) := decoder Γ

example (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    Judges Γ (global x) (equivType (.one .flat (x.fn TT.cat))
      (.one .flat (Display.total (x.fn (.univ 0)) (tests x)))) := globalTyped hx

example : Judges .empty forFlatBases statement := forFlatBasesTyped _

#print axioms RSTT.FlatParameters.Triangle.comparisonTyped
#print axioms RSTT.FlatParameters.Triangle.forFlatBasesTyped
