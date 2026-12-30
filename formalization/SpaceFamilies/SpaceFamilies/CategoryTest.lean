import SpaceFamilies.Centers
import SpaceBridge.Transport
import Cocartesian.Uniform
import SpaceBridge.Fibers

/-! Comparison with the coherent local criterion for category-valued
families, confined to the actual zero row and its strict vertex fibers. -/

open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RSTT.Simplicial.SpaceFamilies
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension DirectedUniverse Split.Parameter

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open SSet HigherToposTheory RSTT.Grothendieck
open LeanFormalizations.Quasicategories

namespace CategoryTest
variable {E B : SSet.{u}} (p : E ⟶ B)

/-- The gap between a coherent local choice and a left fibration is
measured by the strict vertex fibers for an inner fibration. -/
theorem criterion [InnerFibration p] :
    leftFibrations p ↔
      Nonempty (Dual.Cleavage (opFunctor.map p)) ∧
      ∀ x : B.op _⦋0⦌, (Limits.pullback (opFunctor.map p)
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B.op)).KanComplex := by
  rw [uniform_iff, leftFibrations_iff_op_rightFibrations, ← isRightFibration_iff_rightFibrations]
  exact isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber _

theorem all_edges (hp : leftFibrations p) (e : Δ[1] ⟶ E) :
    HigherToposTheory.IsCocartesianEdge p e :=
  (isCocartesianEdge_iff_shared p e).mpr
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations p hp e)

variable {X T : Double.{u+1}} (b : Double.Hom T (diagrams X))

abbrev row := rowZero.map (Transfer.Reedy.map (projection (embed.comp (Double.uncurry b))))

theorem left : leftFibrations (row b) :=
  SpaceBridge.rowLeft ((factor_iff _).mp ⟨Double.uncurry b,rfl⟩)

theorem coherent : Nonempty (Dual.Cleavage (opFunctor.map (row b))) ∧
    ∀ x, (SpaceBridge.fiber (row b) x).KanComplex := by
  have : InnerFibration (row b) := ⟨leftFibrations_le_innerFibrations _ (left b)⟩
  exact ⟨((criterion (row b)).mp (left b)).1, SpaceBridge.fiberKan (left b)⟩

theorem every_edge (e : Δ[1] ⟶ rowZero.obj (obj (Sec.context generic (horns.inclusion.comp
    (embed.comp (Double.uncurry b)))))) :
    HigherToposTheory.IsCocartesianEdge (row b) e :=
  all_edges _ (left b) e

end CategoryTest

namespace Center
open SpaceBridge SpaceBridge.Transport MonoidalCategory
open Transfer.Geometric Families.Covariant
variable {X T : Double.{u+1}} {U : SSet.{u+1}} (h : IsReedyFibrant (obj X))
    (b : Double.Hom T (diagrams X)) (s : ((witness h).pull b).Value)
    (f : Double.Hom (SpaceBridge.Transport.context U) (args h b).total)

/-- Project the chosen center to a family of horizontal arrows. -/
def run : U ⊗ Δ[1] ⟶ elements.{u} :=
  prism (Double.uncurry ((arrow h b s).comp f))

theorem ends :
    SSet.ι₁ ≫ run h b s f = row ((value h b s).map.comp f) := rfl

theorem begins :
    SSet.ι₀ ≫ run h b s f =
      row ((Sec.var pointed Action.start).map.comp ((toInput h b).comp f)) :=
  congrArg (fun x => row ((Sec.var pointed Action.start).map.comp (Double.Hom.comp x f)))
    (input_eq h b s)

theorem over :
    run h b s f ≫ SpaceBridge.family =
      prism (Double.uncurry ((Sec.drop pointed Action.start).comp ((toInput h b).comp f))) :=
  congrArg (fun x => prism (Double.uncurry
    ((Sec.drop pointed Action.start).comp (Double.Hom.comp x f)))) (input_eq h b s)

theorem marked (x : U _⦋0⦌) :
    HigherToposTheory.IsCocartesianEdge SpaceBridge.family
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ run h b s f) :=
  CategoryTest.all_edges _ SpaceBridge.family_left _

end Center

end
end RSTT.Simplicial.SpaceFamilies
