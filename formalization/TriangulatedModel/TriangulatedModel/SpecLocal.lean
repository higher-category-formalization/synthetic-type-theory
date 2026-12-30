import TriangulatedModel.CrispTestsSmall

/-!
# Isomorphisms over a locus of parameters

Before replacing the flat function spaces, specialize at an arbitrary
map of parameter spaces. An isomorphism there can be tested by the
Yoneda condition on contexts factoring through the map. This condition
is preserved by relative function types and by the raw flat functor.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

namespace Crisp.Spec
open Universe.Split
variable {K L : SSet.{u}} {A B C : Fam K}

private theorem congr_bij {U V : Type*} {f g : U → V} (h : Function.Bijective f)
    (w : ∀ u, f u = g u) : Function.Bijective g := funext w ▸ h

def Local (i : L ⟶ K) (m : A ⟶ B) :=
  ∀ (t : Fam K) (r : t.left ⟶ constant.obj L), r ≫ constant.map i = t.hom →
    Function.Bijective (fun a : t ⟶ A => a ≫ m)

variable {i : L ⟶ K} {m : A ⟶ B} (h : Local i m)

include h in
theorem Local.power (D : Fam K) : Local i ((Universe.Split.power D).map m) := by
  intro t r e
  have b := h ((product D).obj t) (first t D ≫ r)
    (by rw [Category.assoc,e]; exact Over.w (Universe.Split.fst D t))
  have b' := ((adj D).homEquiv t B).bijective.comp
    (b.comp ((adj D).homEquiv t A).symm.bijective)
  refine congr_bij b' ?_
  intro f
  change (adj D).homEquiv t B (((adj D).homEquiv t A).symm f ≫ m) = _
  rw [Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply]

include h in
theorem Local.boxed : Local i (Tests.boxed m) := by
  intro t r e
  let a : shapeLock.obj t.left ⟶ constant.obj L :=
    (shapeDiscrete.homEquiv t.left (constant.obj L)).symm r
  let u : Fam K := Over.mk ((shapeDiscrete.homEquiv t.left (constant.obj K)).symm t.hom)
  have w : a ≫ constant.map i = u.hom := by
    change (shapeDiscrete.homEquiv t.left (constant.obj L)).symm r ≫ _ = _
    exact (shapeDiscrete.homEquiv_naturality_right_symm (X := t.left) (Y := constant.obj L) r (constant.map i)).symm.trans
      (congrArg (shapeDiscrete.homEquiv t.left (constant.obj K)).symm e)
  let trans (X : Fam K) : (u ⟶ X) ≃ (t ⟶ raw X) :=
    { toFun := fun f => Over.homMk (shapeDiscrete.homEquiv t.left X.left f.left) (by
        change _ ≫ RSTT.Triangulated.discrete.map X.hom = _
        rw [← Adjunction.homEquiv_naturality_right,Over.w]
        exact (shapeDiscrete.homEquiv _ (constant.obj K)).apply_symm_apply _)
      invFun := fun g => Over.homMk ((shapeDiscrete.homEquiv t.left X.left).symm g.left) (by
        rw [← Adjunction.homEquiv_naturality_right_symm]
        exact congrArg ((shapeDiscrete.homEquiv t.left (constant.obj K)).symm) (Over.w g))
      left_inv := fun f => Over.OverMorphism.ext ((shapeDiscrete.homEquiv t.left X.left).symm_apply_apply f.left)
      right_inv := fun g => Over.OverMorphism.ext ((shapeDiscrete.homEquiv t.left X.left).apply_symm_apply g.left) }
  have b := (trans B).bijective.comp ((h u a w).comp (trans A).symm.bijective)
  refine congr_bij b ?_
  intro f
  apply Over.OverMorphism.ext
  change shapeDiscrete.homEquiv t.left B.left (((shapeDiscrete.homEquiv t.left A.left).symm f.left) ≫ m.left) =
    f.left ≫ RSTT.Triangulated.discrete.map m.left
  rw [Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply]

include h in
theorem Local.thenIso (g : B ⟶ C) [IsIso g] : Local i (m ≫ g) := by
  intro t r e
  let v : (t ⟶ B) ≃ (t ⟶ C) := (asIso g).homToEquiv
  refine congr_bij (v.bijective.comp (h t r e)) ?_
  exact fun a => Category.assoc a m g

include h in
theorem Local.restrict (t : Fam K) (r : t.left ⟶ constant.obj L)
    (e : r ≫ constant.map i = t.hom) : IsIso ((act m).app t).left := by
  have b (D : Fam K) := h ((product D).obj t) (first t D ≫ r)
    (by rw [Category.assoc,e]; exact Over.w (Universe.Split.fst D t))
  obtain ⟨u,w⟩ := (b B).2 (snd B t)
  change u ≫ m = snd B t at w
  have l : ((act m).app t).left ≫ u.left = second t A :=
    congrArg (fun z => Over.Hom.left z) ((b A).1
      (show ((act m).app t ≫ u) ≫ m = snd A t ≫ m from by
        rw [Category.assoc,w,act_snd]))
  have j : u.left ≫ m.left = second t B := congrArg (fun z => Over.Hom.left z) w
  let g := pullback.lift (first t B) u.left
    (show first t B ≫ t.hom = u.left ≫ A.hom from
      (Over.w (Universe.Split.fst B t)).trans (Over.w u).symm)
  have g₁ : g ≫ first t A = first t B := pullback.lift_fst _ _ _
  have g₂ : g ≫ second t A = u.left := pullback.lift_snd _ _ _
  refine ⟨g,?_,?_⟩
  · apply pullback.hom_ext (f := t.hom) (g := A.hom)
    · rw [Category.assoc,Category.id_comp]
      exact (congrArg (((act m).app t).left ≫ ·) g₁).trans (act_first m t)
    · rw [Category.assoc,Category.id_comp]
      exact (congrArg (((act m).app t).left ≫ ·) g₂).trans l
  · apply pullback.hom_ext (f := t.hom) (g := B.hom)
    · rw [Category.assoc,Category.id_comp]
      exact (congrArg (g ≫ ·) (act_first m t)).trans g₁
    · rw [Category.assoc,Category.id_comp]
      refine (congrArg (g ≫ ·) (act_second m t)).trans ?_
      rw [← Category.assoc,g₂,j]

end Crisp.Spec
end RSTT.Triangulated
