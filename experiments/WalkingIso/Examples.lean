import FlatParameters.WalkingNullity

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.Derivation.Push
set_option maxRecDepth 28000

example : shape Form.I TT.edge01 TT.edge12 TT.diagonal TT.collapse 0 = TT.walking 0 := shapeEq

example (Γ : Env) : Judges Γ walkingMap
    (Form.all (Form.U 0) (fun z => Form.arr (TT.rezk z) (diagrams z)) 0) :=
  walkingNullity Γ

example : RSTT.FlatParameters.Derivation.Every .empty
    (trianglesTerm 0 0) (trianglesType 0 0) := trianglesChecked

#print axioms RSTT.FlatParameters.Derivation.Push.walkingNullity
