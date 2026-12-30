import FlatParameters.CoherentCriterion

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.LocalSelection
set_option maxRecDepth 24000
variable {Γ : Env} {x h r : Expr}

example : Judges Γ (raw Derivation.Selection.localProof)
    (statement (fun a => Form.all (TT.dsections a) fun f => prop (TT.localEdge a f))) :=
  localEdgeProp Γ

example : Judges Γ (raw Derivation.Selection.necessary) (statement lose) := forget Γ
example : Judges Γ (raw Derivation.Selection.sufficient) (statement recover) := reattach Γ

example : Judges Γ (raw Derivation.Selection.liftProof)
    (statement fun a => Form.arr (compared a) (prop (TT.hasLocal a))) := uniqueLifts Γ

example (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hr : Judges Γ r (compareLines x h)) :
    Judges Γ (coherentProof x h r) (Test.prop (Categories.coherent x h)) :=
  coherentProp hx hh hr

#print axioms RSTT.FlatParameters.LocalSelection.coherentProp
