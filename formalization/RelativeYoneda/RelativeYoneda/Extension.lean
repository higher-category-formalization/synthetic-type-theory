import RelativeYoneda.Point
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-! Relative extensions, prescribed values and their full spaces of choices. -/
open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open ReedySliceRestriction YonedaArrowComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Split.RelativeYoneda
open VerticalSlice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}

open MonoidalClosed
variable {S T U V : SSet.{u}} {q : S ⟶ T}

theorem extend (h : (monomorphisms SSet).rlp q) (i : K ⟶ L) [Mono i]
    (f : K ⟶ S) (g : L ⟶ T) (e : f ≫ q = i ≫ g) :
    ∃ l : L ⟶ S, i ≫ l = f ∧ l ≫ q = g := by
  let := h i (show Mono i from inferInstance)
  have sq : CommSq f i q g := ⟨e⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

theorem sectionAt (h : (monomorphisms SSet).rlp q) (i : K ⟶ T) [Mono i]
    (f : K ⟶ S) (e : f ≫ q = i) : ∃ l : T ⟶ S, i ≫ l = f ∧ l ≫ q = 𝟙 T :=
  extend h i f (𝟙 _) (e.trans (Category.comp_id _).symm)

theorem sectionOf (h : (monomorphisms SSet).rlp q) : ∃ l : T ⟶ S, l ≫ q = 𝟙 T := by
  let A : T.Subcomplex := ⊥
  obtain ⟨l,_,r⟩ := sectionAt h A.ι (SSet.Subcomplex.isInitialBot.to S) (Subsingleton.elim _ _)
  exact ⟨l,r⟩

/-- Simultaneous restriction of a map L → S to K and projection to T. -/
abbrev boundary (i : K ⟶ L) (p : S ⟶ T) :=
  Functor.PullbackObjObj.ofHasPullback (internalHom (C := SSet.{u})) i p

theorem extensions (h : (monomorphisms SSet).rlp q) (i : K ⟶ L) [Mono i] :
    (monomorphisms SSet).rlp (boundary i q).π := by
  intro U V j hj
  let : Mono j := hj
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  exact (internalHomAdjunction₂.hasLiftingProperty_iff s (boundary i q)).mp
    (h s.ι (SSet.mono_pushoutProduct s))

/-- The space of fillers of a fixed boundary problem is contractible in the
strong sense that its terminal map lifts against all monomorphisms. -/
theorem choices (h : (monomorphisms SSet).rlp q) (i : K ⟶ L) [Mono i]
    (b : (Δ[0] : SSet.{u}) ⟶ (boundary i q).pt) :
    (monomorphisms SSet).rlp (pullback.snd (boundary i q).π b) :=
  (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasPullback _ _) (extensions h i)

theorem choicePath (h : (monomorphisms SSet).rlp q) {f g : K ⟶ S}
    (e : f ≫ q = g ≫ q) :
    ∃ H : K ⊗ SSet.coherentIso ⟶ S,
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H = f ∧
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H = g ∧
      H ≫ q = CartesianMonoidalCategory.fst _ _ ≫ f ≫ q :=
  SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms h rfl e.symm

end
end RSTT.Simplicial.Split.RelativeYoneda
