import FlatParameters.DisjunctionAbstract
import FlatParameters.JoinOperation

/-! Specialize to the join, the pushout of the two projections.
The sum, truncation and pushout operations in the final term are
instances of the three primitive signatures. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def usePrimitive (i : Nat) :=
  lam (inductionType i) fun e => lam (viaType i) fun v =>
  lam (pushout i) fun s => lam (U i) fun p => lam (U i) fun q =>
    app (six v p q (join p q) (inl p q) (inr p q) (glueAt s p q)) (three e s p q)
def primitiveInputs (i : Nat) :=
  arr (inductionType i) (arr (viaType i) (arr (pushout i) (logicalType i)))

theorem primitiveChecked : Every .empty (usePrimitive 0 0) (primitiveInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def applied := Expr.two .app (usePrimitive 0 0) inductionProof
def appliedType (i : Nat) := arr (viaType i) (arr (pushout i) (logicalType i))

theorem appliedChecked : Every .empty applied (appliedType 0 0) :=
  primitiveChecked.app inductionChecked

def eliminate (i : Nat) := evaluate (shift i applied) (via i) (.basic (.pushElim i))

/-- Given propositions P,Q, functions f:P→A and k:Q→A and paths
f x = k y on P × Q, the result contains a map from ∥P+Q∥ to A
and both computation paths at every proof of the disjunction. -/
theorem eliminateTyped (Γ : Env) (i : Nat) :
    Judges Γ (eliminate i) (logicalType i 0) := by
  have h : Judges Γ (shift i applied) (appliedType i 0) := appliedChecked.closed i Γ
  exact (h.app (viaTyped Γ i)).app (.basic (.pushElim i))

end RSTT.FlatParameters.Derivation.Disjunction
