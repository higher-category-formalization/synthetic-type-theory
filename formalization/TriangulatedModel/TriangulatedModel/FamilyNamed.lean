import TriangulatedModel.FamilySubstitution

/-!
# Reindexing a local family gives a term of the pulled predicate

The base change is presented by any pullback square. A local family
after substitution supplies the extension on the entire class of
parameterized lifting problems.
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


namespace Simplicial.Family
open Universe.Split
variable {A D X B : Cubes.{u}} {p : X ⟶ B} {d : D ⟶ A} {k : D ⟶ X} {f : A ⟶ B}
    (s : IsPullback k d p f)

abbrev argument (f : A ⟶ B) := pullback.snd f (base B)
abbrev atComparison (p : X ⟶ B) (f : A ⟶ B) := atMap (argument f) (comparison p)

include s in
theorem of_local [Fibration d] (h : Reflect.Local d) :
    trivialFibrations _ (atComparison p f) := by
  apply (extends_iff _ _ _).mpr
  intro x y j m t ht a b l w e
  let r := regionOf B
  have : Mono r.hom := mono
  have : IsIso (restrict.map r.hom) := iso
  let g := change_square j r
  let po := IsPushout.of_hasPushout (first x r) (changeBase j r)
  let i := po.desc j.left (first y r) g.w
  have M (z : Over (parametersOf B)) : Mono (first z r) :=
    (IsPullback.of_hasPullback z.hom r.hom).flip.mono_snd_of_mono
  have c (z : Over (parametersOf B)) : IsIso (restrict.map (first z r)) :=
    ((IsPullback.of_hasPullback z.hom r.hom).flip.map restrict).isIso_snd_of_isIso
  have : Mono i := po.desc_mono_of_isPullback g
  have := (restrict.map_isPushout po).isIso_inr_of_isIso (c x)
  have z : IsIso (restrict.map i) := by
    have v : restrict.map (pushout.inr (first x r) (changeBase j r)) ≫ restrict.map i =
        restrict.map (first y r) :=
      (restrict.map_comp _ _).symm.trans (congrArg restrict.map (po.inr_desc _ _ g.w))
    rw [← IsIso.eq_inv_comp] at v
    rw [v]
    infer_instance
  let u := po.desc a b e
  have hu : u ≫ (source p).hom = i ≫ y.hom := by
    apply po.hom_ext
    · unfold i u
      rw [← Category.assoc,← Category.assoc _ _ y.hom,po.inl_desc,po.inl_desc,l,Over.w]
    · unfold i u
      rw [← Category.assoc,← Category.assoc _ _ y.hom,po.inr_desc,po.inr_desc]
      exact w
  let v := t ≫ pullback.fst f (base B)
  have hv : v ≫ f = y.hom ≫ base B := by
    rw [ht,Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg (t ≫ ·) pullback.condition)
  let o := pullback.snd (base B) p
  have ho : o ≫ p = (source p).hom ≫ base B := pullback.condition.symm
  have ov : (u ≫ o) ≫ p = (i ≫ v) ≫ f := by
    rw [Category.assoc,ho,← Category.assoc,hu,Category.assoc,Category.assoc i v,hv]
  have := Relative.eliminate i d h
  have sq : CommSq (s.lift _ _ ov) i d v := ⟨s.lift_snd _ _ _⟩
  let g' := pullback.lift y.hom (sq.lift ≫ k)
    (show y.hom ≫ base B = (sq.lift ≫ k) ≫ p by
      rw [Category.assoc,s.w,← Category.assoc,sq.fac_right,hv])
  have g₀ : g' ≫ (source p).hom = y.hom := pullback.lift_fst _ _ _
  have g₁ : g' ≫ o = sq.lift ≫ k := pullback.lift_snd _ _ _
  have eq : i ≫ g' = u := by
    apply pullback.hom_ext
    · change _ ≫ (source p).hom = _
      rw [Category.assoc,g₀]
      exact hu.symm
    · change _ ≫ o = _
      rw [Category.assoc,g₁,← Category.assoc,sq.fac_left,s.lift_fst]
  refine ⟨g',?_,?_,g₀⟩
  · rw [← po.inl_desc _ _ g.w,Category.assoc,eq]
    exact po.inl_desc _ _ _
  · change first y r ≫ g' = b
    rw [← po.inr_desc _ _ g.w,Category.assoc,eq]
    exact po.inr_desc _ _ _

end Simplicial.Family
end RSTT.Triangulated
