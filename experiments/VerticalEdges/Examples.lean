import FlatParameters.MarkedEdges
import FlatParameters.EndpointEquivalence

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.LocalSelection RSTT.FlatParameters.Derivation
set_option maxRecDepth 24000

example (Γ : Env) (i : Nat) :
    Judges Γ (Vertical.criterion i) (Vertical.criterionType i).read :=
  Vertical.criterionTyped Γ i

example : Every .empty Vertical.restored.read (Vertical.reconstructType 0).read :=
  Vertical.restoredTyped
example : Every .empty Vertical.returned.read (Vertical.secondType 0).read :=
  Vertical.returnedTyped

example (Γ : Env) : Judges Γ vertProof (.bind .pi edge vertAt) := vertTyped Γ

open Form
example : Conv (.bind .pi edge vertAt)
    (statement fun a => all (app a lo) fun x => all (pointed a x) fun v =>
      let l := TT.localEdge a (fst v)
      let k := all (pointed a x) fun w =>
        Form.contr (Form.fiber (vertical a x) (forgetMark a x) (label a x v w))
      sum (arr l k) (isEquiv l k)) := vertBeta

#print axioms RSTT.FlatParameters.LocalSelection.vertTyped
#print axioms RSTT.FlatParameters.LocalSelection.vertBeta

example (Γ : Env) (i : Nat) : Judges Γ (Vertical.isEquiv i) (Vertical.isoType i).read :=
  Vertical.isEquivTyped Γ i
