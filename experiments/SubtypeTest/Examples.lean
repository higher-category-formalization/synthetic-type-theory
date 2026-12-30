import FlatParameters.SubtypeEquivalence

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.SubtypeTest
set_option maxRecDepth 28000
variable {Γ : Env} {x h u : Expr}

example : Judges Γ evidence (Triangle.conditions pairs family) :=
  evidenceTyped Γ

example (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hu : Judges Γ u (Test.prop (Categories.coherent x h))) :
    Judges Γ (totalProof x h u) (Test.prop (Triangle.conditions x h)) :=
  conditionsUnique hx hh hu

example (hu : Judges (Γ.lock .flat) u (LocalSelection.compareLines pairs family)) :
    Judges Γ (byPaths u) (.bind .pi (.univ 0) (Test.prop TT.catTest)) :=
  sufficient hu

example (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hu : Judges Γ u (Test.prop (.one .flat (Categories.coherent pairs family)))) :
    Judges Γ (nameProof x h u) (Test.prop (Categories.names x h)) :=
  uniqueName hx hh hu

example : Judges .empty criterion (equivType
    (.one .flat (.bind .pi (.univ 0) (Test.prop TT.catTest)))
    (.one .flat (Test.prop (.one .flat (Categories.coherent pairs family))))) :=
  criterionTyped _

#print axioms RSTT.FlatParameters.SubtypeTest.criterionTyped
#print axioms RSTT.FlatParameters.SubtypeTest.sufficient
