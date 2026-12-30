import TriangulatedModel.ComparisonLifts

/-!
# From the internal restriction to all mapping spaces

A lift for the constant function map over the interval square
gives an extension in every cubical context and across every
vertical boundary. This proves the converse comparison for isSimp.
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


open MonoidalCategory CartesianMonoidalCategory

namespace Simplicial.Test

open Universe.Split

variable {A B D C X : Cubes.{u}} {k : A ⟶ B}

theorem product_square (k : A ⟶ B) (C : Cubes.{u}) :
    IsPullback (k ▷ C) (fst A C) (fst B C) k := by
  refine IsPullback.mk' (whiskerRight_fst _ _) ?_ ?_
  · intro T f g e h
    apply CartesianMonoidalCategory.hom_ext _ _ h
    have a := congrArg (· ≫ snd B C) e
    rw [Category.assoc,Category.assoc,whiskerRight_snd] at a
    exact a
  · intro T f g e
    refine ⟨lift g (f ≫ snd B C),?_,lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerRight_fst,← Category.assoc,lift_fst,e]
    · rw [Category.assoc,whiskerRight_snd,lift_snd]

theorem alternate {p : D ⟶ C} {x y : Over C} {j : x ⟶ y}
    {E F : Cubes.{u}} {r : E ⟶ x.left} {s : F ⟶ y.left} {m : E ⟶ D} {n : F ⟶ D}
    (u : IsPullback r m x.hom p) (v : IsPullback s n y.hom p) {t : E ⟶ F}
    (l : t ≫ s = r ≫ j.left) (w : t ≫ n = m) (h : Relative p X j)
    (a : x.left ⟶ X) (b : F ⟶ X) (e : r ≫ a = t ≫ b) :
    ∃ c : y.left ⟶ X, j.left ≫ c = a ∧ s ≫ c = b := by
  have q : u.isoPullback.hom ≫ changeBase j (Over.mk p) = t ≫ v.isoPullback.hom := by
    apply pullback.hom_ext (f := y.hom) (g := p)
    · rw [Category.assoc,Category.assoc,v.isoPullback_hom_fst,l]
      exact (congrArg (u.isoPullback.hom ≫ ·) (change_first j (Over.mk p))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j.left) u.isoPullback_hom_fst))
    · rw [Category.assoc,Category.assoc,v.isoPullback_hom_snd,w]
      exact (congrArg (u.isoPullback.hom ≫ ·) (change_second j (Over.mk p))).trans u.isoPullback_hom_snd
  have d : first x (Over.mk p) ≫ a = changeBase j (Over.mk p) ≫ v.isoPullback.inv ≫ b := by
    apply (cancel_epi u.isoPullback.hom).mp
    rw [← Category.assoc _ _ a,← Category.assoc u.isoPullback.hom (changeBase j (Over.mk p)),q,Category.assoc t,
      Iso.hom_inv_id_assoc]
    exact (congrArg (· ≫ a) u.isoPullback_hom_fst).trans e
  obtain ⟨c,hc,tc⟩ := h _ _ d
  exact ⟨c,hc,by
    rw [← v.isoPullback_hom_fst,Category.assoc]
    exact (congrArg (v.isoPullback.hom ≫ ·) tc).trans (Iso.hom_inv_id_assoc _ _)⟩

theorem tensor_extend (h : trivialFibrations _ (test regionMap X).left)
    [Mono k] {i j : B ⟶ interval} (c : Covers k i j)
    {K L : Cubes.{u}} (v : K ⟶ L) [Mono v] (a : B ⊗ K ⟶ X) (b : A ⊗ L ⟶ X)
    (w : k ▷ K ≫ a = A ◁ v ≫ b) :
    ∃ g : B ⊗ L ⟶ X, B ◁ v ≫ g = a ∧ k ▷ L ≫ g = b := by
  let x : Over squareBase := Over.mk (fst B K ≫ lift i j)
  let y : Over squareBase := Over.mk (fst B L ≫ lift i j)
  let z : x ⟶ y := Over.homMk (B ◁ v) (by
    change B ◁ v ≫ fst B L ≫ _ = _
    rw [← Category.assoc,whiskerLeft_fst]
    rfl)
  have mz : Mono z.left := (cof_iff _).mp ((cofibration_iff _).mpr
    ((hom_quillen B).map_cofibration v ((cofibration_iff _).mp ((cof_iff _).mpr inferInstance))))
  have rel := relative_of_rlp regionMap X z
    (MorphismProperty.hasLiftingProperty_of_wfs _ _ ((cofibration_iff _).mp
      ((cof_iff _).mpr mz)) h)
  exact alternate ((product_square k K).paste_vert (presentation c).flip)
    ((product_square k L).paste_vert (presentation c).flip)
    (whisker_exchange k v).symm (by rw [← Category.assoc,whiskerLeft_fst]) rel a b w

theorem to_simp (h : trivialFibrations _ (test regionMap X).left) : IsSimp X := by
  intro A B k mk i j c
  suffices t : trivialFibrations _ (along k X) from (mem_trivialFibrations_iff _).mp t |>.2
  rw [← cofibrations_rlp]
  intro K L v hv
  have : Mono (constant.map v) := (NatTrans.mono_iff_mono_app _).mpr fun _ => hv
  constructor
  intro a b sq
  let m := (family B X K).symm a
  let n := (family A X L).symm b
  have w : k ▷ constant.obj K ≫ m = A ◁ constant.map v ≫ n := by
    apply (family A X K).injective
    rw [← family_pre]
    exact (congrArg (· ≫ along k X) ((family B X K).apply_symm_apply a)).trans
      (sq.w.trans ((congrArg (v ≫ ·) ((family A X L).apply_symm_apply b).symm).trans
        ((parameters A).homEquiv_naturality_left v n).symm))
  obtain ⟨g,l,r⟩ := tensor_extend h c (constant.map v) m n w
  refine CommSq.HasLift.mk' ⟨family B X L g,?_,?_⟩
  · exact ((parameters B).homEquiv_naturality_left v g).symm.trans
      ((congrArg (family B X K) l).trans ((family B X K).apply_symm_apply a))
  · rw [family_pre,r]
    exact Equiv.apply_symm_apply _ _

end Simplicial.Test
end RSTT.Triangulated
