import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import TriangulatedModel.Sets
import TriangulatedModel.PathTerms

/-!
# Paths in vertical sets

Precomposition with a weak equivalence determines maps to a set-valued
presheaf. In particular an actual path into such a presheaf is determined
by its initial value. This applies to the split identity display.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace SetPaths
open MonoidalCategory MonoidalClosed

variable {X Y : Cubes.{u}} {S : Sets.{u}}

theorem cancel {i : X ⟶ Y} (h : WeakEquivalence i) {a b : Y ⟶ vertical.obj S}
    (e : i ≫ a = i ≫ b) : a = b := by
  have := components_invert i h
  apply (componentsVertical.homEquiv Y S).symm.injective
  apply (cancel_epi (components.map i)).mp
  rw [← componentsVertical.homEquiv_naturality_left_symm,
    ← componentsVertical.homEquiv_naturality_left_symm,e]

theorem vertex (X : Cubes.{u}) :
    WeakEquivalence (constant.map (Identity.vertex false) ▷ X) := by
  rw [weak_iff]
  intro P
  rw [weakEquivalence_iff]
  change simplicialGeometricWeakEquivalences (Identity.vertex false ▷ X.obj P)
  rw [← tensorHom_id]
  exact simplicialGeometricWeakEquivalences_tensor _ _
    ((weakEquivalence_iff (Identity.vertex false)).mp inferInstance) (simplicialGeometricWeakEquivalences.id_mem _)

theorem atZero (S : Sets.{u}) : Mono (Identity.evalAt false (vertical.obj S)) := by
  constructor
  intro T a b e
  apply uncurry_injective
  apply cancel (vertex T) (S := S)
  rw [← uncurry_pre_app,← uncurry_pre_app]
  exact congrArg uncurry e

theorem mono (p : vertical.obj S ⟶ X) : Mono (Contracts.src p) := by
  have w : Identity.curve p ≫ Identity.evalAt false (vertical.obj S) =
      Contracts.src p ≫ Identity.singleton (vertical.obj S) :=
    (Identity.path_ends p false).trans (Category.assoc (Identity.eval p)
      (Identity.left p) _).symm
  have a := Identity.curve_mono p
  have b := atZero S
  have c : Mono (Identity.curve p ≫ Identity.evalAt false (vertical.obj S)) := mono_comp _ _
  exact mono_of_mono_fac w.symm

theorem src_refl (p : vertical.obj S ⟶ X) :
    Contracts.src p ≫ Identity.refl p = 𝟙 _ := by
  have := mono p
  apply (cancel_mono (Contracts.src p)).mp
  have e : Identity.refl p ≫ Contracts.src p = 𝟙 _ := by
    rw [Contracts.src,← Category.assoc,Identity.refl_over,Identity.diagonal_left]
  rw [Category.assoc,e,Category.comp_id,Category.id_comp]

theorem same (p : vertical.obj S ⟶ X) : Contracts.src p = Contracts.tgt p := by
  have e : Identity.refl p ≫ Contracts.tgt p = 𝟙 _ := by
    rw [Contracts.tgt,← Category.assoc,Identity.refl_over]
    exact pullback.lift_snd _ _ _
  exact (calc
    Contracts.src p = Contracts.src p ≫ Identity.refl p ≫ Contracts.tgt p := by
      rw [e,Category.comp_id]
    _ = _ := by rw [← Category.assoc,src_refl,Category.id_comp])

end SetPaths
end RSTT.Triangulated.Context
