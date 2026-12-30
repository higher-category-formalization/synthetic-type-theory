import FlatParameters.OnlyReturns
open RSTT RSTT.TT RSTT.FlatParameters
set_option maxRecDepth 42000
set_option maxHeartbeats 8800000
variable {Γ : Env} {u v x h r : Expr}

example : Judges (Realization.context Γ) Realization.initialGraph Realization.graphType :=
  Realization.graphTyped Γ

example : Judges (Realization.context Γ) Realization.onGraph
    (Realization.returnType.fn Realization.needed) :=
  Realization.onGraphTyped Γ

example (hu : Judges (Realization.context .empty) u Realization.returnType)
    (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (LocalSelection.coherentProof x h (Realization.allLines (Realization.complete u) x h r v))
      (Test.prop (Categories.coherent x h)) :=
  Realization.liftsUnique hu hx hh hr hv

example (hu : Judges (Realization.context .empty) u Realization.returnType) :
    Judges Γ (SubtypeTest.byPaths (Realization.forPairs (Realization.complete u)))
      (.bind .pi (.univ 0) (Test.prop TT.catTest)) := Realization.codeSubtype hu Γ

#print axioms RSTT.FlatParameters.Realization.graphTyped
#print axioms RSTT.FlatParameters.Realization.onGraphTyped
#print axioms RSTT.FlatParameters.Realization.codeSubtype
