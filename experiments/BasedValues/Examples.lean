import FlatParameters.MarkedValues
open RSTT RSTT.TT RSTT.TT.Form RSTT.FlatParameters
set_option maxRecDepth 23000
set_option maxHeartbeats 4700000

variable {Γ : Env}

def test := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (U 0) fun t => arr (TT.restrictAt a b j t) (all (U 0) fun x =>
    all (arr x t) fun u =>
      TT.restrictAt a b j (Form.sum t fun y => all x fun w => eq y (app u w)))

example : Judges Γ Derivation.Limits.limit (test 0) := Derivation.Limits.literalTyped Γ

example : Judges Γ Derivation.Limits.term (Derivation.Limits.segalGoal 0) :=
  Derivation.Limits.termTyped Γ

example : Judges (Realization.context Γ) Realization.atEvery
    (Realization.atValue (free 0) (free 3) 4) := Realization.atEveryTyped Γ

#print axioms RSTT.FlatParameters.Derivation.Limits.limitTyped
#print axioms RSTT.FlatParameters.Derivation.Limits.termTyped
#print axioms RSTT.FlatParameters.Realization.atEveryTyped
