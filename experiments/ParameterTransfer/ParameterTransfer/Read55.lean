import ParameterTransfer.Formula

/-!
# Reading the actual two open derivations at the concrete classifiers

The only additional symbol used in this instance is the external type X.
No dependent parameter, code for X, or comparison for an implication is
required. The reader and its local operation laws are still inputs.
-/
namespace RSTT.Simplicial.Split.Parameter.Open
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces OpenOrdinary
universe u
noncomputable section

variable {E : Double.{u}} {h : IsReedyFibrant (obj E)}

structure AtObject (h : IsReedyFibrant (obj E)) extends Reader Open.start .nil terminal.{u} where
  input : profile.ty env (.domain 0 : Ty sig 0 0) (constant h)
  boundaries : Formula.Boundaries h profile

namespace AtObject

def instantiate (R : Instance ⟨constant h,TypeOver.unit _⟩)
    (c : Formula.Boundaries h R.profile) : AtObject h :=
  ⟨R.toReader,R.domain,c⟩

variable (R : AtObject h)

theorem left :
    R.profile.ty R.env (OpenSegal.isSegal (.domain 0 : Ty sig 0 0)) (Pasting.isSegal h) :=
  Formula.read R.laws R.boundaries R.input

theorem right :
    R.profile.ty R.env (OpenSegal.restrictionEquiv (.domain 0 : Ty sig 0 0))
      (Pasting.restrictionTest h) :=
  R.laws.criterion horn₂₁InSimplex R.input

theorem predicate_eq : R.predicate parameter = Pasting.isSegal h :=
  (R.agrees _).mp R.left

theorem restriction_eq :
    R.code (OpenSegal.restrictionForm parameter) = Pasting.restrictionTest h :=
  (R.agrees _).mp R.right

theorem forward_code :
    R.code (OpenSegal.theorem55 parameter).1.typed.regular.out =
      arrow (Pasting.isSegal h) (Pasting.restrictionTest h) :=
  (R.agrees _).mp (R.laws.arrow R.left R.right)

theorem backward_code :
    R.code (OpenSegal.theorem55 parameter).2.typed.regular.out =
      arrow (Pasting.restrictionTest h) (Pasting.isSegal h) :=
  (R.agrees _).mp (R.laws.arrow R.right R.left)

/-- Read the forward witness and change only its classifier. -/
def toRestriction (R : AtObject h) :
    (arrow (Pasting.isSegal h) (Pasting.restrictionTest h)).Value :=
  R.arrowValue (OpenSegal.theorem55 parameter).1 R.left R.right

/-- Read the reverse witness and change only its classifier. -/
def fromRestriction (R : AtObject h) :
    (arrow (Pasting.restrictionTest h) (Pasting.isSegal h)).Value :=
  R.arrowValue (OpenSegal.theorem55 parameter).2 R.right R.left

theorem toRestriction_reads :
    R.toRestriction = R.forward_code ▸ R.read (OpenSegal.theorem55 parameter).1.typed := rfl

theorem fromRestriction_reads :
    R.fromRestriction = R.backward_code ▸ R.read (OpenSegal.theorem55 parameter).2.typed := rfl

private def applySection (x y : TypeOver terminal.{u}) (f : (arrow x y).Value) :
    x.Value → y.Value := Geometry.useArrow (x := x) (y := y) f

def forward (R : AtObject h) (x : (Pasting.isSegal h).Value) :
    (Pasting.restrictionTest h).Value :=
  applySection (Pasting.isSegal h) (Pasting.restrictionTest h) R.toRestriction x

def backward (R : AtObject h) (x : (Pasting.restrictionTest h).Value) :
    (Pasting.isSegal h).Value :=
  applySection (Pasting.restrictionTest h) (Pasting.isSegal h) R.fromRestriction x

include R in
theorem viaSource :
    Nonempty (Pasting.isSegal h).Value ↔ IsSegalSpace (obj E) :=
  Iff.trans ⟨Nonempty.map R.forward,Nonempty.map R.backward⟩ (tested h)

end AtObject
end
end RSTT.Simplicial.Split.Parameter.Open
