import TriangulatedModel.CodeExtension

/-!
# The universe of simplicial types is simplicial

A small test of the internal comparison has a union of a prescribed
boundary and the comparable region. This union is unchanged on all
chains. Relative extension of small simplicial families gives the lift.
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

open Universe
local instance : embed.{u}.IsRightAdjoint := inclusion.isRightAdjoint


namespace Codes
open Universe.Split
open _root_.RSTT.Triangulated.Simplicial

theorem size {A B : Cubes.{u+1}} (i : A ⟶ B) [hi : Mono i] (hB : CellSmall B) : CellSmall A := by
  intro j d
  have := hB j d
  exact small_of_injective ((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp
    ((NatTrans.mono_iff_mono_app _).mp hi j) d))

theorem relative_test {x y : Over squareBase.{u+1}} (j : x ⟶ y)
    [Mono j.left] (hy : CellSmall y.left) : Test.Relative regionMap space j := by
  intro a b e
  let p := Over.mk regionMap.{u+1}
  let s := Universe.Split.change_square j p
  let po := IsPushout.of_hasPushout (first x p) (changeBase j p)
  let i := po.desc j.left (first y p) s.w
  have m (z : Over squareBase.{u+1}) : Mono (first z p) :=
    (IsPullback.of_hasPullback z.hom regionMap).flip.mono_snd_of_mono
  have t (z : Over squareBase.{u+1}) : IsIso (restrict.map (first z p)) :=
    covers_iso (pulled (IsPullback.of_hasPullback z.hom regionMap).flip)
  have : Mono i := po.desc_mono_of_isPullback s
  have u := (restrict.map_isPushout po).isIso_inr_of_isIso (t x)
  have w : IsIso (restrict.map i) := by
    have r : restrict.map (pushout.inr (first x p) (changeBase j p)) ≫ restrict.map i =
        restrict.map (first y p) :=
      (restrict.map_comp _ _).symm.trans (congrArg restrict.map (po.inr_desc _ _ s.w))
    rw [← IsIso.eq_inv_comp] at r
    rw [r]
    infer_instance
  obtain ⟨g,c⟩ := extend i (size i hy) hy (po.desc a b e)
  refine ⟨g,?_,?_⟩
  · rw [← po.inl_desc _ _ s.w,Category.assoc,c,po.inl_desc]
  · rw [← po.inr_desc _ _ s.w,Category.assoc,c,po.inr_desc]

theorem comparison_trivial : trivialFibrations _ (Test.comparison space.{u}).left := by
  apply trivialFibration_of_small_tests.{u+1,u}
  intro A B i hA hB hi
  apply Test.rlp_of_relative
  intro x
  exact relative_test _ hB

theorem simplicial : IsSimp space.{u} := Test.to_simp comparison_trivial

theorem internal : Nonempty (⊤_ _ ⟶ Test.type space.{u}) := by
  have := space_fibrant.{u}
  exact (Test.internal _).mpr simplicial

theorem contractible : trivialFibrations _ (Test.proof space.{u}) := by
  have := space_fibrant.{u}
  exact Test.contractible _ simplicial

/-- The comparison on the universe is the actual factorization through its unit. -/
theorem hat_eq : η.app Universe.U.{u} ≫ hat = reflect := rfl

theorem hat_universal :
    Flat.Invertible ((pre (η.app Universe.U.{u})).app space.{u}) := by
  have := space_fibrant.{u}
  have := Universe.fibrant.{u}
  exact universal _ simplicial

theorem axiom7 (n : ℕ) (p : Flat.Model (Flat.Hom (Flat.simplex n) Universe.U.{u}))
    (q : Flat.Model (Flat.Hom (Flat.simplex n) (L.obj Universe.U.{u}))) :
    Flat.Invertible (Flat.push p q ((ihom _).map (η.app Universe.U.{u}))) :=
  Reflect.axiom7 _ n p q

end Codes

/-- Relative units are unchanged on all simplices, including over nonlocal bases. -/
theorem relative_unit_iso {E B : Cubes.{u}} (p : E ⟶ B) :
    IsIso (restrict.map (unit p).left) := by
  have := counit B
  have := counit E
  have i := ((square p).map restrict).isIso_fst_of_isIso
  have h : restrict.map (unit p).left ≫ restrict.map (toTotal p) = restrict.map (η.app E) :=
    (restrict.map_comp _ _).symm.trans (congrArg restrict.map (unit_second p))
  rw [← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

theorem relative7 {E B : Cubes.{u}} (p : E ⟶ B) (n : ℕ)
    (a : Flat.Model (Flat.Hom (Flat.simplex n) E))
    (b : Flat.Model (Flat.Hom (Flat.simplex n) (family p).left)) :
    Flat.Invertible (Flat.push a b ((ihom _).map (unit p).left)) := by
  apply (Flat.invariant _ _ (Flat.push_into _ _ _)).mpr
  have := relative_unit_iso p
  exact (Represent.weak (Shape.chain ⦋n⦌) (unit p).left).mpr
    (inferInstanceAs (WeakEquivalence ((restrict.map (unit p).left).app (op ⦋n⦌))))

end Reflect
end RSTT.Triangulated
