import HAComparison

/-! # A binary operation with two possible decorations

Run from formalization/HAComparison after building the library.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory
open HigherToposTheory (IsCocartesianFibration)
open RSTT RSTT.HAComparison RSTT.FinLifts RSTT.Simplicial.Transfer.FinStar

namespace HAComparisonExamples

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev A := ZMod 2
abbrev pair (q : Prop) : ListObj q A := ⟨2, fun i => if i = 0 then 3 else -1⟩

/-- The HA subspace over the fold. The output color is the sum of the two inputs. -/
abbrev binary (q : Prop) := Operations.space (pair q) (direct (pair q) fold) fold

/-- A simplex in any degree is exactly one output decoration. -/
def binaryLabels (n : SimplexCategoryᵒᵖ) : (binary True).obj n ≃ A :=
  (Operations.read (pair True) (direct (pair True) fold) fold n).trans {
    toFun := fun u => u.val.label 0
    invFun := fun a => ⟨(⟨fold, fun _ => a, .inl trivial, le_rfl⟩ :
      Op (pair True) (direct (pair True) fold)), rfl⟩
    left_inv := by
      intro u
      apply Subtype.ext
      apply Op.ext u.property.symm
      funext i
      exact congrArg u.val.label (Subsingleton.elim 0 i)
    right_inv := fun _ => rfl }

/-- On the same colors the restricted operad has no such operations. -/
example (n : SimplexCategoryᵒᵖ) : IsEmpty ((binary False).obj n) := by
  constructor
  intro s
  let u := Operations.read (pair False) (direct (pair False) fold) fold n s
  have h := u.val.allowed.resolve_left id
  rw [u.property] at h
  exact fold_not_inert h

example : Operad.IsInfinityOperad (projection True A) ∧
    IsCocartesianFibration (projection True A) :=
  ⟨isOperad True A, (HAComparison.cocartesian_iff True A).mpr trivial⟩

example : Operad.IsInfinityOperad (projection False A) ∧
    ¬ IsCocartesianFibration (projection False A) :=
  ⟨isOperad False A, (HAComparison.cocartesian_iff False A).mp⟩

example (φ : ℤ →+ A) : Operad.IsOperadMap (projection False ℤ) (projection True A)
    (nerveMap (relabel False φ) ≫ inclusion A) :=
  (relabel_isOperadMap False φ).comp (inclusion_isOperadMap A)

example : Operad.IsOperadMap (projection False A) (projection True A) (inclusion A) ∧
    ¬ ∃ F, Operad.IsOperadMap (projection True A) (projection False ℤ) F :=
  ⟨inclusion_isOperadMap A, no_reverse A ℤ⟩

/-- The restricted example still has the Segal equivalence for any pair of
coherent projection transports. -/
example (F : ULift.{0} (Fin 2) →
    (nerveFiber (projection False A) (ar 2) ⟶ nerveFiber (projection False A) (ar 1)))
    (h : ∀ i, IsFiberTransport (projection False A) (FinitePointed.ρ (ar 2) i) (F i)) :
    SSet.categoricalEquivalences (Limits.Pi.lift F) :=
  all_transports False A (ar 2) F h

end
end HAComparisonExamples
