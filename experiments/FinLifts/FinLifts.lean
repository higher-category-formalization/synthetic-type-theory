import FinLifts.Classifying
import FinLifts.Family
import FinLifts.Splitting

/-!
# Which maps provide lifts, and which provide products?

For either restriction of the projection the three checks in Higher
Algebra 2.1.1.10 are `inert_lift`, `Projections.decomposition` and
`assemble_projection`. This final test compares the two resulting maps.
-/
namespace RSTT.FinLifts

open HigherToposTheory

theorem contrast (A : Type) [AddCommGroup A] :
    IsCocartesianFibration (p True A) ∧
    ¬ IsCocartesianFibration (p False A) ∧
    ∀ q, ¬ LeanFormalizations.Quasicategories.leftFibrations (p q A) :=
  ⟨everywhere A,restricted A,fun q => not_left q A⟩

end RSTT.FinLifts
