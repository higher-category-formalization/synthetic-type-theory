import FlatParameters.SliceByLines
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Realization
set_option maxRecDepth 44000
set_option maxHeartbeats 6700000
variable {Γ : Env} {x h r v : Expr}

example : Judges (context .empty) inverseData needed := inverseDataTyped .empty

example (hx : Judges Γ x (.univ 0)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (proofSmall x h r v) (Test.prop (Categories.coherent x h)) :=
  lemma31 hx hh hr hv

example (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (LocalSelection.coherentProof x h (localComparison x h r v))
      (Test.prop (Categories.coherent x h)) := lemma31Large hx hh hr hv

example (Γ : Env) : Judges Γ subtypeProof
    (.bind .pi (.univ 0) (Test.prop TT.catTest)) := lemma32 Γ

#print axioms Realization.inverseDataTyped
#print axioms Realization.localChoices
#print axioms Realization.lemma31
#print axioms Realization.lemma31Large
#print axioms Realization.lemma32
#print axioms Directed.byLinesTyped
#print axioms Directed.readsByLines
