import ParameterTransfer.Read55
import ParameterTransfer.MapPaths

/-!
# Comparing open readings with the geometric witnesses of 5.5

The comparison lives in the split path type at the entire function.
It uses no computation rule for the interiors of the two source proofs.
-/
namespace RSTT.Simplicial.Split.Parameter.Open.AtObject
open Transfer Double Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
variable {E : Double.{u}} {h : IsReedyFibrant (obj E)} (R : AtObject h)

theorem forwardPath :
    Nonempty (TypeOver.identity (arrow (Pasting.isSegal h) (Pasting.restrictionTest h))
      (Pasting.toRestriction h) R.toRestriction).Value :=
  Pasting.toPath h _

theorem backwardPath :
    Nonempty (TypeOver.identity (arrow (Pasting.restrictionTest h) (Pasting.isSegal h))
      (Pasting.fromRestriction h) R.fromRestriction).Value :=
  Pasting.fromPath h _

end RSTT.Simplicial.Split.Parameter.Open.AtObject
