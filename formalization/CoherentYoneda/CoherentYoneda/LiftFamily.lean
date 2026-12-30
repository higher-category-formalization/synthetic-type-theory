import CoherentYoneda.Parameters

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
open CartesianMonoidalCategory
namespace Pair
variable {X Z : BisimplicialSet.{u}} (a b : Vertex X)

theorem extend (hx : IsCompleteSegalSpaceSpec X)
    (h : IsReedyFibrant Z) (f : Q Z ⟶ sections a b) :
    ∃ F : Family a b Z, F.horizontal = f := by
  have hp := isReedyLeftFibration_covariantRepresentableProjection hx.1 a
  have hq := isReedyLeftFibration_covariantRepresentableProjection hx.1 b
  have hr := isReedyFibrant_of_isReedyFibration hp.1 hx.1.1
  have hpz : IsReedyFibrant (R a ⊗ Z) := by
    have k := IsPullback.of_is_product (tensorProductIsBinaryProduct (R a) Z) vertexObjectIsTerminal
    exact isReedyFibrant_of_isPullback k
      ((isReedyFibration_iff_isReedyFibrant_of_isTerminal vertexObjectIsTerminal _).mpr hr) h
  let s := sectionSpaceHomEquiv (under b) (under a) _ f
  let g : Q (R a ⊗ Z) ⟶ Q (R b) := ((rowIso a).hom ▷ Q Z) ≫ s.val ≫ (rowIso b).inv
  have t : g ≫ rowZero.map (rep b) = rowZero.map (fst (R a) Z ≫ rep a) := by
    rw [CategoryTheory.Functor.map_comp,← row_proj b,← row_proj a]
    dsimp only [g]
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc, s.property,
      whiskerRight_fst_assoc]
    rfl
  obtain ⟨k,hk,e⟩ := rowExtend hpz hq hx.1 t
  refine ⟨⟨k,hk⟩,?_⟩
  apply (sectionSpaceHomEquiv (under b) (under a) _).injective
  rw [Family.horizontal, Equiv.apply_symm_apply]
  apply Subtype.ext
  dsimp only
  rw [e]
  dsimp only [g]
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      ← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.id_comp]

theorem groupoid (K : SSet.{u}) [K.KanComplex] :
    IsReedyFibrant (coherentNerve.obj K) ∧
      simplicialGeometricWeakEquivalences (Axes.vertical (coherentNerve.obj K)) := by
  let _ : PreservesLimits coherentNerve.{u} := LeanFormalizations.CompleteSegalSpaces.coherentNerveAdjunction.rightAdjoint_preservesLimits
  let : (⊤_ SSet.{u}).Quasicategory := by
    rw [SSet.quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal,SSet.innerFibration_iff]
    exact SSet.innerFibrations.of_isIso _
  have g := Nerve.coherent_left ((leftFibrations_terminal_iff_kanComplex K).mpr inferInstance)
  have t := terminalIsTerminal.isTerminalObj coherentNerve (⊤_ SSet.{u})
  refine ⟨(isReedyFibration_iff_isReedyFibrant_of_isTerminal t _).mp g.1,Axes.comparison ?_⟩
  intro n
  let i := horizontalInitialVertex.{u} n
  let f := coherentNerve.map (terminal.from K)
  let T := coherentNerve.obj (⊤_ SSet.{u})
  let : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (t.isTerminalObj (horizontalWeightedLimitFunctor Δ[n]) T)
      (t.isTerminalObj (horizontalWeightedLimitFunctor Δ[0]) T) _
  let e : CategoryTheory.Arrow.mk (relativeHorizontalRestriction f i) ≅
      CategoryTheory.Arrow.mk (horizontalRestriction (coherentNerve.obj K) i) :=
    CategoryTheory.Arrow.isoMk (Iso.refl _)
      (asIso (pullback.fst (horizontalWeightedLimitMap f Δ[0]) (horizontalRestriction T i)))
      (by rw [Iso.refl_hom, Category.id_comp]; exact (relativeHorizontalRestriction_fst f i).symm)
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff
    (e ≪≫ horizontalRestrictionStdSimplexArrowIso (coherentNerve.obj K) (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))).mp
      (g.2 n)

abbrev probeSpace (a b : Vertex X) := coherentNerve.obj (sections a b)

theorem probeKan (h : IsCompleteSegalSpaceSpec X) : (sections a b).KanComplex := by
  let : (Q X).Quasicategory := row_category h
  exact kanComplex_sectionSpace_left (leftFibrations_joinExtensionsProjection _) _

abbrev presentation := coherentNerveCompRowZeroIso.app (sections a b)

theorem existsComparison (h : IsCompleteSegalSpaceSpec X) :
    ∃ F : Family a b (probeSpace a b), F.horizontal = (presentation a b).hom := by
  let := probeKan a b h
  exact extend a b h (groupoid _).1 _

open HigherToposTheory.WeakExponentialLimit.Dugger

/-- Compare parameterized transformations by a common geometric family,
using no inverse of either evaluation. -/
def through (h : IsCompleteSegalSpaceSpec X) :
    toKanHomotopyCategory.obj (Axes.objects (probeSpace a b)) ≅
      toKanHomotopyCategory.obj (sections a b) :=
  let := probeKan a b h
  invert _ (groupoid (sections a b)).2 ≪≫
    (invert _ (Axes.horizontal_weak (groupoid (sections a b)).1)).symm ≪≫
    toKanHomotopyCategory.mapIso (presentation a b)

theorem independent (h : IsCompleteSegalSpaceSpec X) (F : Family a b (probeSpace a b))
    (e : F.horizontal = (presentation a b).hom) :
    toKanHomotopyCategory.map F.vertical ≫ (sectionComparison a b h).hom = (through a b h).hom := by
  let K := toKanHomotopyCategory.{u}
  let Z := probeSpace a b
  let D := bisimplicialDiagonal.map F.atUnit
  let := probeKan a b h
  let i := invert _ (Axes.horizontal_weak (groupoid (sections a b)).1)
  have eq : (presentation a b).hom ≫ rowLeg a b = Axes.horizontal Z ≫ D :=
    e ▸ F.parametric.2
  apply (cancel_mono (invert _ (row_weak a b h)).hom).mp
  simp only [sectionComparison,through,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,CategoryTheory.Functor.mapIso_hom]
  change K.map F.vertical ≫ K.map (cssLeg a b) =
    K.map (Axes.vertical Z) ≫ i.inv ≫ K.map (presentation a b).hom ≫ K.map (rowLeg a b)
  rw [← CategoryTheory.Functor.map_comp,
    F.parametric.1,← CategoryTheory.Functor.map_comp (f := (presentation a b).hom),eq,
    CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  change _ = _ ≫ i.inv ≫ i.hom ≫ _
  rw [Iso.inv_hom_id_assoc]

theorem verticalEquivalence (h : IsCompleteSegalSpaceSpec X) (F : Family a b (probeSpace a b))
    (e : F.horizontal = (presentation a b).hom) :
    simplicialGeometricWeakEquivalences F.vertical := by
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
  exact IsIso.of_isIso_fac_right (independent a b h F e)

end Pair

end
end RSTT.YonedaBridge
