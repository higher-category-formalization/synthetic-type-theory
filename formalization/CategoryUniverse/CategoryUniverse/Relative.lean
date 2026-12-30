import CategoryUniverse.Restriction
import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor
import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestriction

/-!
# Relative extension from the zero row

Transposing a Reedy fibration between complete Segal spaces gives categorical
fibrations on relative matching maps. A lift can therefore be chosen over a
fixed map of bases and with the prescribed zero row.
-/

open CategoryTheory Functor Limits Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

noncomputable section

namespace RSTT.CategoryUniverse

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

variable {X Y Z : BisimplicialSet.{u}} {p : X ⟶ Y}

theorem relativeMatching_transpose (hp : IsReedyFibration p)
    (hx : IsCompleteSegalSpaceSpec X) (hy : IsCompleteSegalSpaceSpec Y) (n : ℕ) :
    SSet.categoricalFibrations (relativeMatchingMap (horizontalColumnFunctors.flip.map p) n) := by
  let i := (SSet.boundary.{u} n).ι
  let q := horizontalColumnFunctors.flip.map p
  have : SSet.Quasicategory (relativeHorizontalRestrictionTarget q i) :=
    quasicategory_relativeTransposeHorizontalRestrictionTarget p hx hy i
  exact (SSet.categoricalFibrations.arrow_mk_iso_iff
    (relativeHorizontalRestrictionBoundaryArrowIso q n)).mp
      (SSet.categoricalFibrations_of_quasicategoryIsofibrations
        (quasicategoryIsofibrations_relativeTransposeHorizontalRestriction hp hx hy i))

theorem counit_lifts (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z) :
    HasLiftingProperty (verticallyDiscreteAdjRowZero.counit.app Z) p := by
  let S := (Functor.flipping (C:=SimplexCategoryᵒᵖ) (D:=SimplexCategoryᵒᵖ) (E:=Type u)).functor
  apply (S.hasLiftingProperty_iff_of_isEquivalence _ _).mp
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
  · exact fun n => categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hz n
  · exact relativeMatching_transpose hp hx hy

theorem extendRowOver (hp : IsReedyFibration p) (hx : IsCompleteSegalSpaceSpec X)
    (hy : IsCompleteSegalSpaceSpec Y) (hz : IsReedyFibrant Z)
    (a : rowZero.obj Z ⟶ rowZero.obj X) (b : Z ⟶ Y)
    (h : a ≫ rowZero.map p = rowZero.map b) :
    ∃ g : Z ⟶ X, rowZero.map g = a ∧ g ≫ p = b := by
  let A := verticallyDiscreteAdjRowZero.{u}
  let i := A.counit.app Z
  have : HasLiftingProperty i p := counit_lifts hp hx hy hz
  have sq : CommSq ((A.homEquiv _ _).symm a) i p b := by
    constructor
    apply (A.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
      show A.unit.app (rowZero.obj Z) ≫ rowZero.map i = 𝟙 _ from A.right_triangle_components Z]
    exact h.trans (Category.id_comp _).symm
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  have e := congrArg (A.homEquiv _ _) sq.fac_left
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    show A.unit.app (rowZero.obj Z) ≫ rowZero.map i = 𝟙 _ from A.right_triangle_components Z] at e
  exact (Category.id_comp (rowZero.map sq.lift)).symm.trans e

end RSTT.CategoryUniverse
