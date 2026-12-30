import GroupoidAxes.Restriction
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidCore

/-!
# The object space of the coherent nerve

The row at horizontal degree zero sees only the equivalence core, even
before taking geometric weak equivalences. Apply the comparison for Kan
complexes after using this strict isomorphism.
-/

open CategoryTheory Limits Opposite MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open RSTT.RezkComparison RSTT.YonedaBridge
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.FlatComparison
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

open CartesianMonoidalCategory (snd lift)
open GroupoidAxes

/-- The functor at horizontal degree zero. -/
abbrev nerveObjects : SSet.{u} ⥤ SSet.{u} :=
  coherentNerve ⋙ (evaluation _ _).obj (op ⦋0⦌)

private theorem core_factor {A : SSet.{u}} {n : SimplexCategory}
    (g : Δ[0] ⊗ ordinalGroupoidNerve.obj n ⟶ A) :
    ∃ h : Δ[0] ⊗ ordinalGroupoidNerve.obj n ⟶ (SSet.equivalenceCore A : SSet),
      h ≫ (SSet.equivalenceCore A).ι = g := by
  let I := ordinalGroupoidNerve.{u}.obj n
  let k : I ⟶ Δ[0] ⊗ I := lift (SSet.stdSimplex.isTerminalObj₀.from I) (𝟙 I)
  have hk : snd Δ[0] I ≫ k = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [k]
  let h := SSet.Subcomplex.lift _ (ordinalGroupoidNerve_range_le_equivalenceCore (k ≫ g))
  exact ⟨snd Δ[0] I ≫ h, by
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, hk, Category.id_comp]⟩

/-- Applying the coherent nerve at horizontal degree zero sends the
inclusion of the core to an isomorphism, for any simplicial set. -/
theorem isIso_core_objects (A : SSet.{u}) :
    IsIso ((coherentNerve.map (SSet.equivalenceCore A).ι).app (op ⦋0⦌)) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨n⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro x y h
    apply (coherentNerveSimplexEquiv _ _ _).injective
    apply (cancel_mono (SSet.equivalenceCore A).ι).1
    rw [← coherentNerveSimplexEquiv_map, ← coherentNerveSimplexEquiv_map, h]
  · intro y
    obtain ⟨h, hh⟩ := core_factor (coherentNerveSimplexEquiv A ⦋0⦌ n y)
    refine ⟨(coherentNerveSimplexEquiv _ _ _).symm h, ?_⟩
    apply (coherentNerveSimplexEquiv A ⦋0⦌ n).injective
    rw [coherentNerveSimplexEquiv_map, Equiv.apply_symm_apply, hh]

def coreObjectsIso : SSet.equivalenceCoreFunctor.{u} ⋙ nerveObjects ≅ nerveObjects := by
  let m : SSet.equivalenceCoreFunctor.{u} ⋙ nerveObjects ⟶ nerveObjects :=
    CategoryTheory.Functor.whiskerRight SSet.equivalenceCoreInclusion.{u} nerveObjects
  let : IsIso m := (NatTrans.isIso_iff_isIso_app _).2 (fun A => isIso_core_objects A)
  exact asIso m

/-- Restrict the object space to the core and apply the diagonal comparison.
The transformation exists on all simplicial sets. -/
def nerveCore : nerveObjects.{u} ⟶ SSet.equivalenceCoreFunctor where
  app A := coreObjectsIso.inv.app A ≫ Axes.vertical (coherentNerve.obj (SSet.equivalenceCore A)) ≫
    Coherent.project (SSet.equivalenceCore A)
  naturality A B f := by
    rw [← Category.assoc, coreObjectsIso.inv.naturality f, Category.assoc, Category.assoc,
      Category.assoc]
    apply congrArg (coreObjectsIso.inv.app A ≫ ·)
    let k := SSet.equivalenceCoreMap f
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Coherent.project (SSet.equivalenceCore B))
        (Axes.vertical_natural (coherentNerve.map k)).symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (Axes.vertical _ ≫ ·) (Coherent.projection.naturality k))))

/-- The comparison is a factorization of the original restriction to
the diagonal, with the same simplices after inclusion into A. -/
theorem nerveCore_inclusion (A : SSet.{u}) :
    nerveCore.app A ≫ (SSet.equivalenceCore A).ι =
      Axes.vertical (coherentNerve.obj A) ≫ Coherent.project A := by
  apply (cancel_epi (coreObjectsIso.hom.app A)).1
  change _ ≫ (coreObjectsIso.inv.app A ≫ _ ≫ _) ≫ _ = _
  rw [Category.assoc, coreObjectsIso.hom_inv_id_app_assoc, Category.assoc]
  let i := (SSet.equivalenceCore A).ι
  refine Eq.trans (congrArg (Axes.vertical _ ≫ ·) (Coherent.projection.naturality i).symm) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Coherent.project A)
      (Axes.vertical_natural (coherentNerve.map i))).trans (Category.assoc _ _ _))

theorem nerveCore_weak (A : SSet.{u}) [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (nerveCore.app A) := by
  let : (SSet.equivalenceCore A : SSet).KanComplex := kanComplex_equivalenceCore A
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso (coreObjectsIso.inv.app A))
    (Coherent.object_projection (SSet.equivalenceCore A))

end
end RSTT.FlatComparison
