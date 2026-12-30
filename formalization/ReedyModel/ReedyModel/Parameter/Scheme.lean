import ReedyModel.Parameter.Source

/-!
# Reading a polymorphic source proof at an external parameter

A single certificate expands uniformly at every syntactic instantiation.
The semantic input instantiates the formal parameter itself. There is
no requirement that a type already in the source presents that input.
-/
namespace RSTT.Simplicial.Split.Parameter.Passage.Source
open Transfer Transfer.Reedy LeanFormalizations.CompleteSegalSpaces Ordinary
noncomputable section
universe u

abbrev Scheme := ∀ {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {A : Ty sig n m}, IsType B Γ A → Pair B Γ A

structure Uniform (s : Scheme) where
  right : Passage .segal .restriction
  left : Passage .restriction .segal
  check : ∀ {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
    {A : Ty sig n m} (t : IsType B Γ A), proofs t right left = s t

def theorem55 : Uniform (fun t => Segal.theorem55 t) := ⟨forward,backward,fun t => expansion t⟩

namespace Uniform
variable {s : Scheme} (d : Uniform s) {E : Double.{u}} (h : IsReedyFibrant (obj E))

def atType {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}
    (t : IsType B Γ A) : Certificate t (s t) := ⟨d.right,d.left,d.check t⟩

def toRestriction : (arrow (Pasting.isSegal h) (Pasting.restrictionTest h)).Value :=
  (model h).denote d.right

def fromRestriction : (arrow (Pasting.restrictionTest h) (Pasting.isSegal h)).Value :=
  (model h).denote d.left

theorem uniqueRight (d' : Uniform s) :
    Nonempty (TypeOver.identity (arrow (Pasting.isSegal h) (Pasting.restrictionTest h))
      (d.toRestriction h) (d'.toRestriction h)).Value :=
  coherent h d.right d'.right

theorem uniqueLeft (d' : Uniform s) :
    Nonempty (TypeOver.identity (arrow (Pasting.restrictionTest h) (Pasting.isSegal h))
      (d.fromRestriction h) (d'.fromRestriction h)).Value :=
  coherent h d.left d'.left

include d in
theorem viaScheme : Nonempty (Pasting.isSegal h).Value ↔ IsSegalSpace (obj E) :=
  transfer h d.right d.left

end Uniform

/-- Apply the certified scheme of both implications to any Reedy fibrant E. -/
theorem transfer55 {E : Double.{u}} (h : IsReedyFibrant (obj E)) :
    Nonempty (Pasting.isSegal h).Value ↔ IsSegalSpace (obj E) :=
  theorem55.viaScheme h

end
end RSTT.Simplicial.Split.Parameter.Passage.Source
