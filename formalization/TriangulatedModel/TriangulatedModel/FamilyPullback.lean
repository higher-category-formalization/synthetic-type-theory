import TriangulatedModel.FamilyExtension

/-!
# Applying the slice comparison in a given context

A lifting problem can use arbitrary presentations of the pullbacks.
Here the comparison region lies over S, the family of values over B,
and the context is interpreted by a map S → B.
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

variable {B X D H : Cubes.{u}} (p' : X ⟶ B) (γ : S ⟶ B)
  {k : D ⟶ y.left} {l : D ⟶ r.left} {u : H ⟶ x.left} {v : H ⟶ D}

abbrev reindex := Over.mk (pullback.fst γ p')

theorem apply_ext (h : Extends r (reindex p' γ) j)
    (pb : IsPullback k l y.hom r.hom) (sq : IsPullback u v j.left k)
    (a : x.left ⟶ X) (b : D ⟶ X)
    (ha : a ≫ p' = x.hom ≫ γ) (hb : b ≫ p' = k ≫ y.hom ≫ γ)
    (w : u ≫ a = v ≫ b) :
    ∃ g : y.left ⟶ X, j.left ≫ g = a ∧ k ≫ g = b ∧ g ≫ p' = y.hom ≫ γ := by
  let m := pb.isoPullback.inv
  have t : m ≫ k = first y r := pb.isoPullback_inv_fst
  let z := sq.lift (first x r) (changeBase j r ≫ m) (by
    rw [Category.assoc,t,change_first])
  have zl : z ≫ u = first x r := sq.lift_fst _ _ _
  have zr : z ≫ v = changeBase j r ≫ m := sq.lift_snd _ _ _
  let left := pullback.lift x.hom a ha.symm
  let right := pullback.lift (k ≫ y.hom) b ((Category.assoc _ _ _).trans hb.symm)
  have l₀ : left ≫ (reindex p' γ).hom = x.hom := pullback.lift_fst _ _ _
  have l₁ : left ≫ pullback.snd γ p' = a := pullback.lift_snd _ _ _
  have r₀ : (m ≫ right) ≫ (reindex p' γ).hom = first y r ≫ y.hom := by
    rw [Category.assoc,show right ≫ (reindex p' γ).hom = k ≫ y.hom from pullback.lift_fst _ _ _,
      ← Category.assoc,t]
  have r₁ : right ≫ pullback.snd γ p' = b := pullback.lift_snd _ _ _
  have e : first x r ≫ left = changeBase j r ≫ m ≫ right := by
    apply pullback.hom_ext
    · change _ ≫ (reindex p' γ).hom = _ ≫ (reindex p' γ).hom
      rw [Category.assoc,l₀,Category.assoc,r₀,← Category.assoc,change_first,Category.assoc,Over.w]
    · rw [Category.assoc,l₁,Category.assoc,Category.assoc,r₁,← zl,← Category.assoc _ m,
        ← zr,Category.assoc,Category.assoc,w]
  obtain ⟨c,d,f,g⟩ := h left (m ≫ right) l₀ r₀ e
  refine ⟨c ≫ pullback.snd γ p',?_,?_,?_⟩
  · rw [← Category.assoc,d,l₁]
  · rw [← Category.assoc,← pb.isoPullback_hom_fst,Category.assoc]
    exact (congrArg (pb.isoPullback.hom ≫ ·) f |>.trans (Iso.hom_inv_id_assoc _ _) |>
      congrArg (· ≫ pullback.snd γ p')) |>.trans r₁
  · rw [Category.assoc,← pullback.condition,← Category.assoc]
    exact congrArg (· ≫ γ) g

end Simplicial.Family
end RSTT.Triangulated
