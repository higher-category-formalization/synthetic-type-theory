import TriangulatedModel.FamilyConst

/-!
# The constant function comparison for local families

A local fibration is orthogonal to any mono that becomes an
isomorphism on simplices. This holds internally in every slice.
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
variable {S A C : Cubes.{u}} (r p : Over S) {x y : Over S} (j : x ⟶ y)

theorem constant_fib [Mono r.hom] [Fibration r.hom] [Fibration p.hom] :
    Fibration (const r p).left := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L i hi
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp hi
  have := (cof_iff _).mp c
  apply to_rlp
  intro f a b l t e
  let j : Over.mk (i ≫ f) ⟶ Over.mk f := Over.homMk i rfl
  have sq := (change_square j r).flip
  have : Mono (first (Over.mk f) r) :=
    (IsPullback.of_hasPullback f r.hom).flip.mono_snd_of_mono
  have : Mono j.left := inferInstanceAs (Mono i)
  have : Mono (changeBase j r) := sq.mono_fst_of_mono
  have : WeakEquivalence (changeBase j r) :=
    Products.arg_weak r.hom (x := f) (i := i) rfl
  obtain ⟨g,m,n,d⟩ := Universe.Split.glue sq ((mem_trivialCofibrations_iff _).mpr
    ⟨(cof_iff _).mpr inferInstance,inferInstance⟩) hi p.hom b a f t l e.symm
  exact ⟨g,n,m,d⟩

variable [Mono r.hom] [IsIso (restrict.map r.hom)] [Fibration p.hom]

theorem extend [Mono j.left] (h : Reflect.Local p.hom) : Extends r p j := by
  intro a b l t e
  let s := change_square j r
  let po := IsPushout.of_hasPushout (first x r) (changeBase j r)
  let i := po.desc j.left (first y r) s.w
  have m (z : Over S) : Mono (first z r) :=
    (IsPullback.of_hasPullback z.hom r.hom).flip.mono_snd_of_mono
  have d (z : Over S) : IsIso (restrict.map (first z r)) :=
    ((IsPullback.of_hasPullback z.hom r.hom).flip.map restrict).isIso_snd_of_isIso
  have : Mono i := po.desc_mono_of_isPullback s
  have u := (restrict.map_isPushout po).isIso_inr_of_isIso (d x)
  have w : IsIso (restrict.map i) := by
    have v : restrict.map (pushout.inr (first x r) (changeBase j r)) ≫ restrict.map i =
        restrict.map (first y r) :=
      (restrict.map_comp _ _).symm.trans (congrArg restrict.map (po.inr_desc _ _ s.w))
    rw [← IsIso.eq_inv_comp] at v
    rw [v]
    infer_instance
  have := Relative.eliminate i p.hom h
  have sq : CommSq (po.desc a b e) i p.hom y.hom := by
    constructor
    apply po.hom_ext
    · unfold i
      rw [← Category.assoc,← Category.assoc _ _ y.hom,po.inl_desc,po.inl_desc,l,Over.w]
    · unfold i
      rw [← Category.assoc,← Category.assoc _ _ y.hom,po.inr_desc,po.inr_desc,t]
  refine ⟨sq.lift,?_,?_,sq.fac_right⟩
  · rw [← po.inl_desc _ _ s.w,Category.assoc,sq.fac_left,po.inl_desc]
  · rw [← po.inr_desc _ _ s.w,Category.assoc,sq.fac_left,po.inr_desc]

theorem trivial (h : Reflect.Local p.hom) : trivialFibrations _ (const r p).left := by
  rw [← cofibrations_rlp]
  intro K L i hi
  have mi := (cof_iff _).mp ((cofibration_iff _).mpr hi)
  apply to_rlp
  intro f
  exact @extend _ r p _ _ _ inferInstance inferInstance inferInstance mi h

end Simplicial.Family
end RSTT.Triangulated
