import NormalizedYoneda.Recognition

/-! Right transport along a whole family of edges. -/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer TwistedTransfer.Laws RSTT.Simplicial Corepresentation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200


open SSet
variable {T E C : SSet.{u}} {p : E ⟶ C}
  {a b c : T ⟶ E} {l : T ⊗ Δ[1] ⟶ C}

def base (f : T ⟶ E) := fst T Δ[1] ≫ f

private abbrev edgePoint (T : SSet.{u}) : T ⟶ T ⊗ Δ[0] :=
  CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)

private theorem final_or_initial (T : SSet.{u}) :
    T ◁ (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2)) =
      fst T Δ[1] ≫ SSet.ι₀ := by
  rw [show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) by
        simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]
        exact congrArg SSet.stdSimplex.map (by decide),
      MonoidalCategory.whiskerLeft_comp]
  have h : T ◁ stdSimplex.σ (0 : Fin 1) = fst T Δ[1] ≫ edgePoint T := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [edgePoint]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, Category.assoc]
  rfl

private theorem initial (T : SSet.{u}) :
    edgePoint T ≫ T ◁ stdSimplex.δ (1 : Fin 2) = SSet.ι₀ := by rfl

private theorem finalPt (T : SSet.{u}) :
    edgePoint T ≫ T ◁ stdSimplex.δ (0 : Fin 2) = SSet.ι₁ := by rfl

theorem motion_endpoints (h : Motion p l a b) :
    SSet.ι₀ ≫ l = a ≫ p ∧ SSet.ι₁ ≫ l = b ≫ p := by
  obtain ⟨_,rfl,rfl,rfl⟩ := h
  simp

theorem backward (hp : rightFibrations p) (t : SSet.ι₁ ≫ l = b ≫ p) :
    ∃ a, Motion p l a b := by
  have s : rightAnodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2)) := by
    rw [← terminalHornIso_hom_ι]
    apply (rightFibrations.llp).comp_mem _ _ (MorphismProperty.of_isIso _ _)
    exact fun _ _ q hq ↦ hq _ (rightHornInclusions.intro (1 : Fin 2) (by decide))
  have sq : CommSq (fst T Δ[0] ≫ b) (T ◁ stdSimplex.δ (0 : Fin 2)) p l := ⟨by
    have hh : fst T Δ[0] ≫ edgePoint T = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [edgePoint]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [Category.assoc, ← t, ← finalPt, ← Category.assoc, ← Category.assoc, hh, Category.id_comp]⟩
  have : HasLiftingProperty (T ◁ stdSimplex.δ (0 : Fin 2)) p :=
    rightAnodyneExtensions_whiskerLeft T s _ hp
  exact ⟨_, sq.lift, sq.fac_right, rfl, by simp only [← finalPt, Category.assoc, sq.fac_left, edgePoint, lift_fst_assoc, Category.id_comp]⟩

/-- Two arrows above the same base edge ending at the same point
determine a vertical edge in either order. -/
theorem common_end (hp : rightFibrations p) (u : Motion p l a c) (v : Motion p l b c) :
    Motion p (base (a ≫ p)) a b := by
  obtain ⟨f,hf,rfl,rfl⟩ := u
  obtain ⟨g,hg,rfl,e⟩ := v
  have k : stdSimplex.δ (0 : Fin 2) ≫ curry f = stdSimplex.δ (0 : Fin 2) ≫ curry g := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
    have hh : fst T Δ[0] ≫ edgePoint T = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [edgePoint]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← finalPt, Category.assoc, Category.assoc] at e
    have w := congrArg (fst T Δ[0] ≫ ·) e.symm
    rwa [← Category.assoc,← Category.assoc (fst _ _) (edgePoint T),hh,Category.id_comp] at w
  obtain ⟨w,wf,wg⟩ := horn₂₂.isPushout.exists_desc _ _ k
  let d := T ◁ stdSimplex.σ (0 : Fin 2) ≫ l
  have sq : CommSq w (SSet.horn 2 2).ι ((ihom T).map p) (curry d) := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · unfold d
      rw [← Category.assoc,wf,← Category.assoc,horn.ι_ι,
        ← curry_natural_right,hf,← curry_natural_left,
        ← MonoidalCategory.whiskerLeft_comp_assoc,
        show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ by
        simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]
        exact (congrArg SSet.stdSimplex.map (show _ = 𝟙 ⦋1⦌ by decide)).trans (SSet.stdSimplex.map_id _),
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · unfold d
      rw [← Category.assoc,wg,← Category.assoc,horn.ι_ι,
        ← curry_natural_right,hg,← curry_natural_left,
        ← MonoidalCategory.whiskerLeft_comp_assoc,
        show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ by
        simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]
        exact (congrArg SSet.stdSimplex.map (show _ = 𝟙 ⦋1⦌ by decide)).trans (SSet.stdSimplex.map_id _),
        MonoidalCategory.whiskerLeft_id, Category.id_comp]⟩
  have hl : HasLiftingProperty (SSet.horn 2 2).ι ((ihom T).map p) :=
    rightFibrations_ihom_map T hp _ (.intro (2 : Fin 3) (by decide))
  let t := uncurry sq.lift
  have tf : T ◁ stdSimplex.δ (1 : Fin 3) ≫ t = f := by
    unfold t
    rw [← uncurry_natural_left, ← horn.ι_ι_assoc (2 : Fin 3) 1 (by decide),
      sq.fac_left, wf, uncurry_curry]
  have tg : T ◁ stdSimplex.δ (0 : Fin 3) ≫ t = g := by
    unfold t
    rw [← uncurry_natural_left, ← horn.ι_ι_assoc (2 : Fin 3) 0 (by decide),
      sq.fac_left, wg, uncurry_curry]
  refine ⟨T ◁ stdSimplex.δ (2 : Fin 3) ≫ t, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    unfold t
    rw [← uncurry_natural_right, sq.fac_right, uncurry_curry]
    unfold d
    rw [
      ← MonoidalCategory.whiskerLeft_comp_assoc, base, Category.assoc _ f, hf, final_or_initial, Category.assoc]
  · rw [← tf, ← initial, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [CosimplicialObject.δ, ← Functor.map_comp]
    congr 4; decide
  · rw [← tg, ← finalPt, ← initial, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [CosimplicialObject.δ, ← Functor.map_comp]
    congr 4; decide


end
end RSTT.NormalizedYoneda
