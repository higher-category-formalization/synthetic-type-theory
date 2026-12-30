import SpaceCompleteness.Contract
import RezkComparison.Ambient
import LeanFormalizations.Quasicategories.CoherentIntervalSimplices

/-! Compare the horizontal weight with the HCFP coherent interval. -/
open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Completeness
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse Triangle Triangle.Based
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


def identification : space.{u} J ≅ SSet.coherentIso :=
  NatIso.ofComponents (fun d =>
    (Equiv.ulift.trans (SSet.coherentIso.simplexVerticesEquiv d.unop.len).symm).toIso)
    (by intro d e f; apply ConcreteCategory.hom_ext; intro x; rfl)

theorem atSource : (std.{u} 0).hom ≫ SSet.coherentIso.sourceInclusion =
    weight originMap ≫ identification.hom := by
  ext d x
  rfl

abbrev cutMap := RSTT.RezkComparison.Ambient.restrict (obj Spaces.{u}) (weight originMap)
def comparison : CategoryTheory.Arrow.mk (map res.{u}) ≅ CategoryTheory.Arrow.mk cutMap :=
  CategoryTheory.Arrow.isoMk (expIso _ _) (expIso _ _) (exp_pre _ _).symm

theorem cutFib : IsReedyFibration cutMap.{u} := by
  let : Mono (weight.{u+1} originMap) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro x y _
    exact ULift.ext (Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _)
  let s := CategoryTheory.Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom
    (verticallyDiscrete.map (weight.{u+1} originMap)) (terminal.from (obj Spaces.{u})) terminalIsTerminal
  exact isReedyFibration_verticallyDiscreteLeibnizCotensor _
    ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal _).mpr
      DirectedUniverse.fibrant) s

theorem restriction_triv : IsReedyTrivialFibration cutMap.{u} := by
  obtain ⟨M,c⟩ := compatible.{u+1}
  let _ := M
  have h := (c.fib _).mpr cutFib.{u}
  rw [← c.triv,mem_trivialFibrations_iff]
  refine ⟨h,?_⟩
  rw [weakEquivalence_iff, ← MorphismProperty.arrow_mk_iso_iff (weakEquivalences BisimplicialSet) comparison, c.weak]
  exact weak

theorem complete : IsRezkComplete (obj Spaces.{u}) := by
  unfold IsRezkComplete
  apply (MorphismProperty.arrow_mk_iso_iff _ (weightedChange _ _ _ _ atSource Spaces)).mp
  rw [← SSet.rlp_monomorphisms]
  exact RSTT.RezkComparison.Ambient.weight _ _ restriction_triv

theorem css : IsCompleteSegalSpaceSpec (obj Spaces.{u}) := ⟨segal_space,complete⟩

theorem finite : IsReedyTrivialFibration (RSTT.RezkComparison.Ambient.restrict
    (obj Spaces.{u}) RSTT.RezkComparison.Weight.source) :=
  ((RSTT.RezkComparison.a25 _).mp css).2.2

end
end RSTT.Simplicial.DirectedUniverse.Completeness
