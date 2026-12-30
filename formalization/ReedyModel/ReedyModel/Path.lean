import ReedyModel.Structure

/-!
# Inputs to identity elimination and weak relative function extensionality

These statements concern individual lifting problems. Stability of
chosen solutions under substitution is a further coherence condition.
-/
open CategoryTheory Limits HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u v
section
variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {B E H R Y : C}

/-- A dependent eliminator at a given reflexivity map with the computation equation. -/
theorem eliminate_path (r : E ⟶ H) [Cofibration r] [WeakEquivalence r]
    (q : Y ⟶ H) [Fibration q] (d : E ⟶ Y) (hd : d ≫ q = r) :
    ∃ j : H ⟶ Y, j ≫ q = 𝟙 H ∧ r ≫ j = d := by
  have sq : CommSq d r q (𝟙 H) := ⟨by simpa using hd⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

private theorem section_of_trivial (p : E ⟶ B) [IsCofibrant B]
    (hp : trivialFibrations C p) : ∃ s : B ⟶ E, s ≫ p = 𝟙 B := by
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff p).mp hp
  have sq : CommSq (initial.to E) (initial.to B) p (𝟙 B) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- For a trivial display the endpoint fibration of any relative path
object is trivial. Only the first endpoint equation is needed. -/
theorem endpoints_trivial {p : E ⟶ B} {l t : R ⟶ E}
    (sq : IsPullback l t p p) (hp : trivialFibrations C p)
    (r : E ⟶ H) [WeakEquivalence r] (q : H ⟶ R) [Fibration q]
    (e : r ≫ q ≫ l = 𝟙 E) : trivialFibrations C q := by
  have ht : trivialFibrations C l := by
    rw [← cofibrations_rlp] at hp ⊢
    exact (cofibrations C).rlp.of_isPullback sq.flip hp
  have : WeakEquivalence l := ((mem_trivialFibrations_iff l).mp ht).2
  have : WeakEquivalence (q ≫ l) := weakEquivalence_of_precomp_of_fac e
  have : WeakEquivalence q := weakEquivalence_of_postcomp q l
  exact mem_trivialFibrations q

/-- A center and a path from that center to the variable point in the fiber. -/
theorem contract_trivial {p : E ⟶ B} {l t : R ⟶ E}
    [IsCofibrant B] [IsCofibrant E]
    (sq : IsPullback l t p p) (hp : trivialFibrations C p)
    (r : E ⟶ H) [WeakEquivalence r] (q : H ⟶ R) [Fibration q]
    (e : r ≫ q ≫ l = 𝟙 E) :
    ∃ (s : B ⟶ E) (h : E ⟶ H), s ≫ p = 𝟙 B ∧
      h ≫ q ≫ l = p ≫ s ∧ h ≫ q ≫ t = 𝟙 E := by
  obtain ⟨s, hs⟩ := section_of_trivial p hp
  obtain ⟨_, hq⟩ := (mem_trivialFibrations_iff q).mp (endpoints_trivial sq hp r q e)
  have w : (p ≫ s) ≫ p = 𝟙 E ≫ p := by simp [hs]
  have f : CommSq (initial.to H) (initial.to E) q (sq.lift _ _ w) := ⟨by simp⟩
  refine ⟨s, f.lift, hs, ?_, ?_⟩
  · rw [← Category.assoc, f.fac_right, sq.lift_fst]
  · rw [← Category.assoc, f.fac_right, sq.lift_snd]

/-- A contraction makes p a retract of the endomorphism projecting onto
its chosen section. Two-out-of-three suffices for that endomorphism.
No fibrancy of B is used. -/
theorem contraction_iff {p : E ⟶ B} {l t : R ⟶ E}
    [IsCofibrant B] [IsCofibrant E] [Fibration p]
    (sq : IsPullback l t p p) (r : E ⟶ H) [WeakEquivalence r]
    (q : H ⟶ R) [Fibration q]
    (e₀ : r ≫ q ≫ l = 𝟙 E) (e₁ : r ≫ q ≫ t = 𝟙 E) :
    trivialFibrations C p ↔
      ∃ (s : B ⟶ E) (h : E ⟶ H), s ≫ p = 𝟙 B ∧
        h ≫ q ≫ l = p ≫ s ∧ h ≫ q ≫ t = 𝟙 E := by
  refine ⟨fun hp => contract_trivial sq hp r q e₀, ?_⟩
  rintro ⟨s, h, hs, h₀, h₁⟩
  have : WeakEquivalence (q ≫ l) := weakEquivalence_of_precomp_of_fac e₀
  have : WeakEquivalence (q ≫ t) := weakEquivalence_of_precomp_of_fac e₁
  have : WeakEquivalence h := weakEquivalence_of_postcomp_of_fac h₁
  have hw : WeakEquivalence (p ≫ s) := h₀ ▸ (inferInstance : WeakEquivalence (h ≫ q ≫ l))
  have ret : RetractArrow p (p ≫ s) :=
    { i := CategoryTheory.Arrow.homMk (𝟙 E) s (by simp)
      r := CategoryTheory.Arrow.homMk (𝟙 E) p (by simp [hs])
      retract := by ext <;> simp [hs] }
  exact ⟨mem_fibrations p, MorphismProperty.of_retract ret ((weakEquivalence_iff _).mp hw)⟩

end

/-- Specialize the criterion to the same Reedy classes used for the horn
and endpoint tests. All ambient bisimplicial sets are cofibrant. -/
theorem reedy_contraction :
    ∃ M : ModelCategory BisimplicialSet.{u}, letI := M
      ∀ ⦃B E H R : BisimplicialSet.{u}⦄ ⦃p : E ⟶ B⦄ ⦃l t : R ⟶ E⦄,
        IsReedyFibration p → IsPullback l t p p →
        ∀ (r : E ⟶ H) (q : H ⟶ R), WeakEquivalence r → IsReedyFibration q →
          r ≫ q ≫ l = 𝟙 E → r ≫ q ≫ t = 𝟙 E →
          (IsReedyTrivialFibration p ↔
            ∃ (s : B ⟶ E) (h : E ⟶ H), s ≫ p = 𝟙 B ∧
              h ≫ q ≫ l = p ≫ s ∧ h ≫ q ≫ t = 𝟙 E) := by
  obtain ⟨M, cof, fib, triv⟩ := model.{u}
  let _ := M
  have hc (X : BisimplicialSet.{u}) : IsCofibrant X := by
    rw [isCofibrant_iff, cofibration_iff, cof]
    exact inferInstanceAs (Mono _)
  refine ⟨M, ?_⟩
  intro B E H R p l t hp sq r q hr hq e₀ e₁
  have hB := hc B
  have hE := hc E
  have hP := (fib _).mpr hp
  have hQ := (fib _).mpr hq
  exact (triv p).symm.trans (contraction_iff sq r q e₀ e₁)

end RSTT.Simplicial.Transfer.Reedy
