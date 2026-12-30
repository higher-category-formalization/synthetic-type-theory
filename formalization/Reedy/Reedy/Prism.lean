import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-! Collapse the bottom and the initial edge of a prism to its initial
vertex. The top section then recovers the initial-vertex lifting test. -/
open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SSet
abbrev endpoint := (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

private def shrink (n : ℕ) : (Fin 2 × Fin (n+1)) →o Fin (n+1) where
  toFun z := if z.1 = 0 then 0 else z.2
  monotone' := by
    intro x y h
    by_cases hy : y.1 = 0
    · have hx : x.1 = 0 := le_antisymm (hy ▸ h.1) (Fin.zero_le _)
      simp [hx, hy]
    by_cases hx : x.1 = 0
    · simp [hx, hy]
    simpa only [hx,hy,ite_false] using h.2

def collapse (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n] where
  app d := TypeCat.ofHom fun z => stdSimplex.objMk ((shrink n).comp
    ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    rfl

def above (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[n] :=
  SSet.ι₁ ≫ (β_ _ _).hom

private theorem toZero {A : SSet.{u}} (f g : A ⟶ Δ[0]) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext; intro z; apply stdSimplex.ext; intro i
  exact (show ∀ x y : Fin 1, x = y by decide) _ _

theorem startTest {X Y : SSet.{u}} (p : X ⟶ Y) (n : ℕ)
    (s : (curriedTensor SSet).PushoutObjObj endpoint (horizontalInitialVertex n))
    (h : HasLiftingProperty s.ι p) :
    HasLiftingProperty (horizontalInitialVertex n) p := by
  let j := horizontalInitialVertex.{u} n
  let l : (Δ[1] ⊗ Δ[0] : SSet.{u}) ⟶ Δ[0] := CartesianMonoidalCategory.snd _ _
  let r : (Δ[0] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[0] := CartesianMonoidalCategory.fst _ _
  let q := s.isPushout.desc l r (toZero _ _)
  have c : q ≫ j = s.ι ≫ collapse n := by
    apply s.isPushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, s.inl_ι, IsPushout.inl_desc]
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z; apply stdSimplex.ext; intro k
      change (0 : Fin (n+1)) = if z.1 k = 0 then 0 else 0
      simp
    · rw [← Category.assoc, ← Category.assoc, s.inr_ι, IsPushout.inr_desc]
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z; apply stdSimplex.ext; intro k
      have hz : z.1 k = 0 := (show ∀ x y : Fin 1, x = y by decide) _ _
      change 0 = if (SimplexCategory.δ (1 : Fin 2)).toOrderHom (z.1 k) = 0 then 0 else z.2 k
      rw [hz]; rfl
  have a : above.{u} n ≫ collapse n = 𝟙 _ := by
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z; apply stdSimplex.ext; intro k; rfl
  have b : above.{u} 0 ≫ s.inl ≫ s.ι = j ≫ above n := by
    rw [s.inl_ι]
    rfl
  refine ⟨fun {f g} sq => ?_⟩
  have t : CommSq (q ≫ f) s.ι p (collapse n ≫ g) := by
    constructor
    rw [Category.assoc, sq.w, ← Category.assoc, c, Category.assoc]
  refine ⟨⟨⟨above n ≫ t.lift, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, ← b, Category.assoc, Category.assoc, t.fac_left,
      ← Category.assoc (f := s.inl), ← Category.assoc]
    have ht : above 0 ≫ s.inl ≫ q = 𝟙 _ := toZero _ _
    rw [ht, Category.id_comp]
  · rw [Category.assoc, t.fac_right, ← Category.assoc, a, Category.id_comp]

end
end RSTT.Simplicial.Transfer.Reedy
