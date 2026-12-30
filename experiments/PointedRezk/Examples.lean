import FlatParameters.InitialPoint

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.Pointed
set_option maxRecDepth 32000

example (Γ : Env) (i : Nat) : Judges Γ (Derivation.PointedRezk.preservation i)
    (Derivation.PointedRezk.preserveType i).read :=
  Derivation.PointedRezk.preservationTyped Γ i

example (Γ : Env) : Judges Γ result (statement 0) := Pointed.rezk Γ

example (Γ : Env) : Judges Γ (quantify fixed)
    (Form.all (Form.pow (Form.U 0)) (fun a =>
      Form.arr (given a) (Form.all (Form.app a Form.lo)
        fun b => TT.rezk (LocalSelection.pointed a b))) 0) :=
  atStart Γ

example (Γ : Env) : Judges Γ (quantify compare) (diagramTest 0) :=
  diagrams Γ

#print axioms RSTT.FlatParameters.Pointed.diagrams
