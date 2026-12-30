import ParameterTransfer.Certificate
import ParameterTransfer.Read55

/-!
# A certificate for the pair of open proofs at the external symbol X

The two witnesses are checked at their expanded source terms. The
interpretation of their derived rules is independent of an OpenCopy
reader. If one is supplied there is also a path to each of its results.
-/
namespace RSTT.Simplicial.Split.Parameter.Open
open Transfer Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Passage
noncomputable section
universe u
variable {E : Double.{u}} (h : IsReedyFibrant (obj E))

def checked : Certificate parameter (OpenSegal.theorem55 parameter) := certificate parameter

def forward55 : (arrow (Pasting.isSegal h) (Pasting.restrictionTest h)).Value :=
  checked.toRestriction h

def backward55 : (arrow (Pasting.restrictionTest h) (Pasting.isSegal h)).Value :=
  checked.fromRestriction h

theorem transfer55 : Nonempty (Pasting.isSegal h).Value ↔ IsSegalSpace (obj E) :=
  checked.viaProof h

variable {h}

theorem agreesForward (R : AtObject h) :
    Nonempty (TypeOver.identity (arrow (Pasting.isSegal h) (Pasting.restrictionTest h))
      (forward55 h) R.toRestriction).Value :=
  Pasting.LocalProp.path
    (Pasting.LocalProp.implies (Pasting.isSegal h) _ (Pasting.rightProp h)) _ _

theorem agreesBackward (R : AtObject h) :
    Nonempty (TypeOver.identity (arrow (Pasting.restrictionTest h) (Pasting.isSegal h))
      (backward55 h) R.fromRestriction).Value :=
  Pasting.LocalProp.path
    (Pasting.LocalProp.implies (Pasting.restrictionTest h) _ (Pasting.leftProp h)) _ _

end
end RSTT.Simplicial.Split.Parameter.Open
