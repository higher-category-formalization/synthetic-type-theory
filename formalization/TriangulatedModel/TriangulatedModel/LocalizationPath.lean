import TriangulatedModel.LocalFibration

/-!
# Transporting computations through an acyclic fibration

Two maps with equal projection through a trivial fibration are
joined by a vertical path. Postcomposition sends it to the actual
identity type used for path induction in the model.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


open MonoidalCategory MonoidalClosed
namespace Reflect
variable {X Y E B : Cubes.{u}} (k : X ⟶ Y) (p : E ⟶ B)

section
open Identity
variable {D Z : Cubes.{u}} (q : Z ⟶ D)

theorem trivial_boundary (t : trivialFibrations _ q) :
    trivialFibrations _ (boundary q).π := by
  rw [← cofibrations_rlp]
  intro K L j hj
  have : Mono (constant.map endInclusion.{u}) :=
    (NatTrans.mono_iff_mono_app _).mpr fun _ => inferInstanceAs (Mono endInclusion)
  have := (cof_iff j).mp ((cofibration_iff _).mpr hj)
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u})
    (constant.map endInclusion) j
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q (boundary q)).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _
      ((cofibration_iff _).mp ((cof_iff _).mpr (mixed_mono _ Q))) t)

theorem image_path (t : trivialFibrations _ q) (a b : X ⟶ Z) (w : a ≫ q = b ≫ q)
    (u : Z ⟶ E) (s : D ⟶ B) (z : u ≫ p = q ≫ s)
    (f g : X ⟶ E) (l : a ≫ u = f) (r : b ≫ u = g) (h : f ≫ p = g ≫ p) :
    ∃ d : X ⟶ space p f g h, d ≫ over p f g h = 𝟙 _ := by
  have : Cofibration (initial.to X) := (cof_iff _).mpr inferInstance
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (trivial_boundary q t)
  have sq : CommSq (initial.to _) (initial.to X) (boundary q).π (data q a b w) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have m : sq.lift ≫ (pre (constant.map endInclusion)).app Z = endpoints a b := by
    rw [← π_pre q endInclusion,← Category.assoc,sq.fac_right]
    exact pullback.lift_fst _ _ _
  have n : sq.lift ≫ (exp pathWeight).map q = (a ≫ q) ≫ still pathWeight D := by
    rw [← π_post q endInclusion,← Category.assoc,sq.fac_right]
    exact pullback.lift_snd _ _ _
  let path := sq.lift ≫ (exp pathWeight).map u
  have e : path ≫ (boundary p).π = 𝟙 X ≫ data p f g h := by
    rw [Category.id_comp]
    apply (boundary p).isPullback.hom_ext
    · rw [Category.assoc,π_pre]
      have post : (exp pathWeight).map u ≫ (pre (constant.map endInclusion)).app E =
          (pre (constant.map endInclusion)).app Z ≫ (exp ends).map u :=
        (pre (constant.map endInclusion)).naturality u
      unfold path
      rw [Category.assoc,post,← Category.assoc,m,endpoints_post,l,r]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc,π_post]
      unfold path
      rw [Category.assoc,← Functor.map_comp,z,Functor.map_comp,← Category.assoc,n,
        Category.assoc,still_natural,← Category.assoc,Category.assoc a,← z,← Category.assoc a,l]
      exact (pullback.lift_snd _ _ _).symm
  exact ⟨pullback.lift path (𝟙 _) e,pullback.lift_snd _ _ _⟩
end

end Reflect
end RSTT.Triangulated
