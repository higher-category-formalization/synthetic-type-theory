import ParameterTransfer.Expand
import ParameterTransfer.Rules

/-!
# Certificates for proof transfer at the derived rules of 5.5

A certificate must expand to the specified pair of source witnesses,
including their typing derivations. Target interpretation factors through
the certificate. Different choices give paths in the two function types.
It does not require a total interpreter for the extended syntax.
-/
namespace RSTT.Simplicial.Split.Parameter.Passage
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open OpenOrdinary OpenSegal
noncomputable section
universe u
variable {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m} {A : Ty sig n m}
  {E : Double.{u}}

abbrev Pair (B : Base theory n) (Γ : Ctx sig n m) (A : Ty sig n m) :=
    Witness B Γ ((isSegal A).arrow (restrictionEquiv A)) ×
    Witness B Γ ((restrictionEquiv A).arrow (isSegal A))

structure Certificate (t : IsType B Γ A) (w : Pair B Γ A) where
  right : Passage .segal .restriction
  left : Passage .restriction .segal
  expands : proofs t right left = w

def certificate (t : IsType B Γ A) : Certificate t (theorem55 t) :=
  ⟨forward,backward,expansion t⟩

namespace Certificate
variable {t : IsType B Γ A} {w : Pair B Γ A}
  (d : Certificate t w) (h : IsReedyFibrant (obj E))

def toRestriction :
    (arrow (Pasting.isSegal h) (Pasting.restrictionTest h)).Value :=
  (model h).denote d.right

def fromRestriction :
    (arrow (Pasting.restrictionTest h) (Pasting.isSegal h)).Value :=
  (model h).denote d.left

theorem uniqueRight (d' : Certificate t w) :
    Nonempty (TypeOver.identity (arrow (Pasting.isSegal h) (Pasting.restrictionTest h))
      (d.toRestriction h) (d'.toRestriction h)).Value :=
  coherent h d.right d'.right

theorem uniqueLeft (d' : Certificate t w) :
    Nonempty (TypeOver.identity (arrow (Pasting.restrictionTest h) (Pasting.isSegal h))
      (d.fromRestriction h) (d'.fromRestriction h)).Value :=
  coherent h d.left d'.left

include d in
theorem viaProof : Nonempty (Pasting.isSegal h).Value ↔ IsSegalSpace (obj E) :=
  transfer h d.right d.left

end Certificate
end
end RSTT.Simplicial.Split.Parameter.Passage
