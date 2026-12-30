import CoreComparison.Paths
import CoreComparison.Nerve

/-!
The object space of a complete Segal space is weakly equivalent to
the equivalence core of its quasicategory. The map depends on a lift.
Its homotopy class is natural and independent of that choice.
-/
open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory
open RSTT.RezkComparison.GroupoidAxes RSTT.YonedaBridge
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

namespace RSTT.FlatComparison
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
variable {X Y Z : BisimplicialSet.{u}}

theorem unique {f g : X ⟶ Y} (hx : IsReedyFibrant X) (hy : IsCompleteSegalSpaceSpec Y)
    (e : rowZero.map f = rowZero.map g) (d : SimplexCategoryᵒᵖ) :
    Nonempty (SSet.Homotopy (f.app d) (g.app d)) := by
  let D := verticallyDiscreteAdjRowZero.{u}
  have h : D.counit.app X ≫ f = D.counit.app X ≫ g := by
    exact (D.counit_naturality f).symm.trans
      ((congrArg (fun k => verticallyDiscrete.map k ≫ D.counit.app Y) e).trans (D.counit_naturality g))
  exact vertical (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hx) hy h d

theorem row_iso (hx : IsCompleteSegalSpaceSpec X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : X ⟶ Y) (hf : IsIso (rowZero.map f)) (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences (f.app d) := by
  obtain ⟨g,hg⟩ := full hy.1.1 hx (inv (rowZero.map f))
  have l : rowZero.map (f ≫ g) = rowZero.map (𝟙 X) := by
    rw [Functor.map_comp,hg,IsIso.hom_inv_id,CategoryTheory.Functor.map_id]
  have r : rowZero.map (g ≫ f) = rowZero.map (𝟙 Y) := by
    rw [Functor.map_comp,hg,IsIso.inv_hom_id,CategoryTheory.Functor.map_id]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse (f := f.app d)
    ⟨g.app d, unique hx.1.1 hx l d, unique hy.1.1 hy r d⟩

abbrev nerve (X : BisimplicialSet.{u}) := coherentNerve.obj (rowZero.obj X)

theorem complete (h : IsCompleteSegalSpaceSpec X) : IsCompleteSegalSpaceSpec (nerve X) := by
  have : (rowZero.obj X).Quasicategory := h.1.quasicategory_rowZero
  exact coherentNerve_completeSegal_conditions_of_quasicategory _

def lift (h : IsCompleteSegalSpaceSpec X) : X ⟶ nerve X :=
  Classical.choose (full h.1.1 (complete h) (Coherent.row (rowZero.obj X)).inv)

theorem lift_row (h : IsCompleteSegalSpaceSpec X) :
    rowZero.map (lift h) = (Coherent.row (rowZero.obj X)).inv :=
  Classical.choose_spec (full h.1.1 (complete h) (Coherent.row (rowZero.obj X)).inv)

theorem lift_weak (h : IsCompleteSegalSpaceSpec X) (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences ((lift h).app d) :=
  row_iso h (complete h) _ (by rw [lift_row]; infer_instance) d

def comparison (h : IsCompleteSegalSpaceSpec X) :
    Axes.objects X ⟶ SSet.equivalenceCoreFunctor.obj (rowZero.obj X) :=
  (lift h).app (op ⦋0⦌) ≫ nerveCore.app (rowZero.obj X)

theorem comparison_weak (h : IsCompleteSegalSpaceSpec X) :
    simplicialGeometricWeakEquivalences (comparison h) := by
  have : (rowZero.obj X).Quasicategory := h.1.quasicategory_rowZero
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (lift_weak h _) (nerveCore_weak _)

theorem row_natural {A B : SSet.{u}} (f : A ⟶ B) :
    rowZero.map (coherentNerve.map f) ≫ (Coherent.row B).hom = (Coherent.row A).hom ≫ f := by
  rw [← Coherent.row_project,← Coherent.row_project,← Category.assoc,
    ← Axes.horizontal_natural,Category.assoc]
  exact (congrArg (Axes.horizontal _ ≫ ·) (Coherent.projection.naturality f)).trans
    (Category.assoc _ _ _).symm

theorem lift_natural (hx : IsCompleteSegalSpaceSpec X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    Nonempty (SSet.Homotopy ((f ≫ lift hy).app d)
      ((lift hx ≫ coherentNerve.map (rowZero.map f)).app d)) := by
  apply unique hx.1.1 (complete hy)
  rw [Functor.map_comp,Functor.map_comp,lift_row,lift_row]
  apply (cancel_mono (Coherent.row (rowZero.obj Y)).hom).mp
  rw [Category.assoc,Category.assoc,row_natural,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id]

theorem post {A B C : SSet.{u}} {f g : A ⟶ B} (r : B ⟶ C)
    (e : Nonempty (SSet.Homotopy f g)) : Nonempty (SSet.Homotopy (f ≫ r) (g ≫ r)) := by
  obtain ⟨h⟩ := e
  refine ⟨⟨h.h ≫ r,?_,?_,?_⟩⟩
  · rw [← Category.assoc,h.h₀]; rfl
  · rw [← Category.assoc,h.h₁]; rfl
  · ext t x; exact x.1.property.elim

theorem natural (hx : IsCompleteSegalSpaceSpec X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : X ⟶ Y) :
    Nonempty (SSet.Homotopy (f.app (op ⦋0⦌) ≫ comparison hy)
      (comparison hx ≫ SSet.equivalenceCoreMap (rowZero.map f))) := by
  unfold comparison
  rw [Category.assoc,← show nerveObjects.map (rowZero.map f) ≫ nerveCore.app _ =
    nerveCore.app _ ≫ SSet.equivalenceCoreMap (rowZero.map f) from nerveCore.naturality _]
  simp only [← Category.assoc]
  exact post _ (lift_natural hx hy f (op ⦋0⦌))

end
end RSTT.FlatComparison
