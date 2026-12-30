import VerticalSlice.Evaluation

/-!
# Pointed changes of source over the base

The comparison uses HCFP's actual restriction map. Restriction along an
isomorphism is an isomorphism for every coefficient. No fibrancy or
completeness assumption is needed for this step.
-/
open LeanFormalizations.Quasicategories
open LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split.VerticalSlice
open Transfer Transfer.Double Transfer.Reedy Families
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000


section
variable {A B E X : BisimplicialSet.{u}} (p : E ⟶ X) (e : A ≅ B) (g : B ⟶ X)

theorem invertible_restriction : IsIso (restriction e.hom p g) := by
  refine isIso_of_yoneda_map_bijective _ fun K => ⟨?_,?_⟩
  · intro a b w
    apply ReedySliceRestriction.hom_ext p g
    apply (cancel_epi (e.hom ▷ verticalParameter K)).mp
    rw [← family_restriction,← family_restriction]
    exact congrArg (family p (e.hom ≫ g)) w
  · intro b
    let t := (verticalSliceMappingSpaceHomEquiv p g K).symm
      ⟨e.inv ▷ _ ≫ family p (e.hom ≫ g) b,by
        rw [Category.assoc,family_comp,CartesianMonoidalCategory.whiskerRight_fst_assoc,
          e.inv_hom_id_assoc]⟩
    refine ⟨t,?_⟩
    apply ReedySliceRestriction.hom_ext p (e.hom ≫ g)
    have h : family p g t = e.inv ▷ _ ≫ family p (e.hom ≫ g) b :=
      congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p g K).apply_symm_apply _)
    rw [family_restriction,h,← Category.assoc,← comp_whiskerRight,e.hom_inv_id,
      id_whiskerRight,Category.id_comp]

theorem transport {f : A ⟶ X} {i : vertexObject ⟶ A} {j : vertexObject ⟶ B}
    (hf : e.hom ≫ g = f) (hi : i ≫ e.hom = j)
    (h : IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation p f i))) :
    IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation p g j)) := by
  subst f j
  let t := congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌) =>
    pullback (p.app (op ⦋0⦌)) z) (congrArg verticalPoint (Category.assoc i e.hom g).symm)
  have c {U V : SSet.{u}} {q : U ⟶ V} {x y : (Δ[0] : SSet.{u}) ⟶ V} (a : x = y) :
      eqToHom (congrArg (fun z => pullback q z) a) ≫ pullback.fst _ _ = pullback.fst _ _ := by
    subst y
    rw [eqToHom_refl,Category.id_comp]
  have w : restriction e.hom p g ≫ verticalSlicePointEvaluation p (e.hom ≫ g) i ≫ eqToHom t =
      verticalSlicePointEvaluation p g (i ≫ e.hom) := by
    apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc,Category.assoc,c (congrArg verticalPoint (Category.assoc i e.hom g).symm),
      restriction_evaluation_fst]
  have := invertible_restriction p e g
  rw [← w,Functor.map_comp,Functor.map_comp]
  infer_instance
end

theorem transfer_iso {E X A S : Double.{u}}
    (p : Hom E X) (f : Hom A X) (i : Hom Split.terminal A)
    (ev : Hom S (Sec.context p (f.comp i)))
    (r : ∀ W : Double.{u}, Hom W S ≃ Sec p (f.comp (snd W A)))
    (rn : ∀ {W U : Double.{u}} (b : Hom W S) (k : Hom U W),
      r U (b.comp k) = (r W b).pull (over k A))
    (atPoint : ∀ {W : Double.{u}} (b : Hom W S),
      (Sec.var p (f.comp i)).map.comp (ev.comp b) =
        (r W b).map.comp (pair (.id W) (i.comp (Split.forget W))))
    (he : Levelwise ev) {T : BisimplicialSet.{u}} (e : obj A ≅ T) (g : T ⟶ obj X)
    (j : vertexObject ⟶ T) (hf : e.hom ≫ g = map f) (hi : vertex i ≫ e.hom = j) :
    IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation (map p) g j)) :=
  transport _ e g hf hi (transfer p f i ev r rn atPoint he)

end
end RSTT.Simplicial.Split.VerticalSlice
