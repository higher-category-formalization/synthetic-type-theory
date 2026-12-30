import TaggedFamilies
import Lean

open Lean RSTT.Simplicial.Split.Tagged

noncomputable section
open RSTT.Simplicial RSTT.Simplicial.Split RSTT.Simplicial.Transfer
universe u
variable {X : Double.{u}} (A : Ty X) (P : Ty A.total)

/-- The external display of an actual Π need not determine its tag. -/
example (i : Nat) :
    (Ty.leaf i (A.pi P).d (A.pi P).name).forget = (A.pi P).forget ∧
      Ty.leaf i (A.pi P).d (A.pi P).name ≠ A.pi P := by
  refine ⟨rfl,fun h => ?_⟩
  have k : Tag.leaf i (A.pi P).d = Tag.pi A.tag P.tag := congrArg Ty.tag h
  cases k

example (s : P.Value) : (A.pi P).Value := Split.lam s
example (f : (A.pi P).Value) : P.Value := Split.applyAt P.name f

example {B : Ty X} {Q : Ty B.total} (h : A.pi P = B.pi Q) (s : P.Value) :
    ∃ t : Q.Value, HEq s t := by
  obtain ⟨e,k⟩ := Ty.pi_inj h
  subst B
  cases eq_of_heq k
  exact ⟨s,HEq.rfl⟩

end
#print axioms Ty.pi_inj
#print axioms Ty.sigma_inj
#print axioms Ty.identity_inj
#print axioms Ty.extension_inj
#print axioms Ty.leaf_inj
#print axioms Ty.pi_pull
#print axioms Ty.sigma_pull
#print axioms Ty.id_pull
#print axioms Ty.extension_pull
#print axioms cwf
#print axioms forget_pair
#print axioms value_read
#print axioms read_value

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Split.Tagged).isPrefixOf (privateToUserName n) then
      acc.push n
    else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No tagged family declarations found"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} tagged family declarations."
