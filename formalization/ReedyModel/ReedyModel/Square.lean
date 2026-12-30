import HigherToposTheory.Chapter1.HomotopyPullback

/-! A fibrant cospan computes its own homotopy pullback. The comparison
can land in any chosen strict pullback of the two legs. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

namespace RSTT.Simplicial.Transfer.Reedy
universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {P X B Y T : C} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
  {l : T ⟶ X} {r : T ⟶ B} {d : P ⟶ T}

theorem homotopy_iff (sq : CommSq a b p q) (h : IsPullback l r p q)
    (dl : d ≫ l = a) (dr : d ≫ r = b)
    [IsFibrant Y] [Fibration p] [Fibration q] [Fibration d] :
    IsHomotopyPullback sq ↔ trivialFibrations C d := by
  let R : FibrantCospanResolution p q :=
    { base := Y, left := X, right := B, f := p, g := q
      k := 𝟙 Y, i := 𝟙 X, j := 𝟙 B
      i_f := by simp
      j_g := by simp
      fibrant_base := inferInstance
      fibration_f := inferInstance
      fibration_g := inferInstance
      weakEquivalence_k := inferInstance
      weakEquivalence_i := inferInstance
      weakEquivalence_j := inferInstance }
  have e : R.comparison sq = d ≫ h.isoPullback.hom := by
    apply pullback.hom_ext
    · exact (R.comparison_fst sq).trans (by
        change a ≫ 𝟙 X = (d ≫ h.isoPullback.hom) ≫ pullback.fst p q
        rw [Category.comp_id, Category.assoc, h.isoPullback_hom_fst, dl])
    · exact (R.comparison_snd sq).trans (by
        change b ≫ 𝟙 B = (d ≫ h.isoPullback.hom) ≫ pullback.snd p q
        rw [Category.comp_id, Category.assoc, h.isoPullback_hom_snd, dr])
  rw [isHomotopyPullback_iff sq R, e, weakEquivalence_postcomp_iff,
    mem_trivialFibrations_iff]
  exact ⟨fun hd => ⟨inferInstance,hd⟩,And.right⟩

end RSTT.Simplicial.Transfer.Reedy
