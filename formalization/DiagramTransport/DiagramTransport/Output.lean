import DiagramTransport.Sections

/-! A strict base change of classifiers and an isomorphism of test objects
induce an isomorphism of the actual section spaces. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open CartesianMonoidalCategory
namespace Output
variable {P T D E B C : SSet.{u}} {p : E ⟶ B} {q : T ⟶ C}
  {u : E ⟶ T} {v : B ⟶ C} (h : IsPullback u p q v)
  (i : P ≅ D) (g : D ⟶ B) (r : P ⟶ C) (e : i.hom ≫ g ≫ v = r)

def change (h : IsPullback u p q v) (i : P ≅ D) (g : D ⟶ B) (r : P ⟶ C) (e : i.hom ≫ g ≫ v = r) : sectionSpace p g ⟶ sectionSpace q r :=
  (sectionSpaceHomEquiv _ _ _).symm ⟨i.hom ▷ _ ≫ Sections.run (𝟙 _) ≫ u, by
    rw [Category.assoc,Category.assoc,h.w,← Category.assoc (Sections.run _),Sections.over,
      Category.assoc,whiskerRight_fst_assoc,e]⟩

include h e
theorem run_change {K : SSet.{u}} (f : K ⟶ sectionSpace p g) :
    Sections.run (f ≫ change h i g r e) = i.hom ▷ K ≫ Sections.run f ≫ u := by
  rw [Sections.pre,Sections.run,change,Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc,whisker_exchange,Category.assoc,← Category.assoc (D ◁ f),
    ← Sections.pre,Category.comp_id]

theorem iso : IsIso (change h i g r e) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  constructor
  · intro a b hab
    apply Sections.ext
    apply h.hom_ext
    · apply (cancel_epi (i.hom ▷ K)).mp
      rw [← run_change h i g r e,← run_change h i g r e]
      exact congrArg Sections.run hab
    · rw [Sections.over,Sections.over]
  intro t
  have he : (i.inv ▷ K ≫ Sections.run t) ≫ q =
      (CartesianMonoidalCategory.fst _ _ ≫ g) ≫ v := by
    rw [Category.assoc,Sections.over,whiskerRight_fst_assoc,← e,
      Iso.inv_hom_id_assoc,Category.assoc]
  let l := h.lift _ _ he
  let a := (sectionSpaceHomEquiv p g K).symm ⟨l,h.lift_snd _ _ he⟩
  refine ⟨a,Sections.ext ?_⟩
  change Sections.run (a ≫ _) = _
  have ha : Sections.run a = l := by unfold a; rw [Sections.run,Equiv.apply_symm_apply]
  rw [run_change,ha]
  unfold l
  rw [IsPullback.lift_fst,← Category.assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,
    Category.id_comp]

end Output

end
end RSTT.Simplicial.DiagramTransport
