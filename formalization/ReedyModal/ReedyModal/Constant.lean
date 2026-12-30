import ReedyModal.Base

/-! The initial and terminal evaluations on a Reedy fibrant resolution of a
constant simplicial space are trivial Reedy fibrations. -/
open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}
open OpenCodes.Geometry
local instance kanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

theorem constLeft {j : Hom (flat X) B} (hj : Levelwise j) (h : Fib (terminalMap B)) :
    IsReedyLeftFibration (map (terminalMap B)) := by
  refine ⟨h, fun n => ?_⟩
  let T := obj unitObject.{u}
  let i := horizontalInitialVertex.{u} n
  let f := map (terminalMap B)
  let : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (terminalObj.isTerminalObj (horizontalWeightedLimitFunctor Δ[n]) T)
      (terminalObj.isTerminalObj (horizontalWeightedLimitFunctor Δ[0]) T) _
  let a : CategoryTheory.Arrow.mk (relativeHorizontalRestriction f i) ≅
      CategoryTheory.Arrow.mk (horizontalRestriction (obj B) i) :=
    CategoryTheory.Arrow.isoMk (CategoryTheory.Iso.refl _)
      (asIso (pullback.fst (horizontalWeightedLimitMap f Δ[0]) (horizontalRestriction T i)))
      (by rw [CategoryTheory.Iso.refl_hom, Category.id_comp]; exact (relativeHorizontalRestriction_fst f i).symm)
  apply ((MorphismProperty.monomorphisms SSet).rlp.arrow_mk_iso_iff a).mpr
  rw [← SSet.modelCategoryQuillen.cofibrations_eq,cofibrations_rlp,mem_trivialFibrations_iff]
  have : Mono i := by
    apply (NatTrans.mono_iff_mono_app _).mpr; intro d
    apply (mono_iff_injective _).mpr
    exact fun _ _ _ => ULift.ext (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine ⟨horizontalRestriction_fibration_of_isReedyFibrant
    ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj f).mp h) i,?_⟩
  let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  rw [weakEquivalence_iff]
  apply ((weakEquivalences _).arrow_mk_iso_iff (horizontalRestrictionStdSimplexArrowIso (obj B) v)).mpr
  apply (weakEquivalences _).of_precomp _ _ (hj (_root_.Opposite.op ⦋n⦌))
  rw [← (map j).naturality v.op]
  have he : (obj (flat X)).map v.op = 𝟙 ((obj (flat X)).obj (_root_.Opposite.op ⦋0⦌)) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
    intro x; exact X.id x
  rw [he]
  exact hj (_root_.Opposite.op ⦋0⦌)

theorem unitEnd (i : Fin 2) : Triv (atEnd unitObject.{u} i) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have he : (still unitObject.{u}).comp (atEnd unitObject i) = .id _ :=
    Hom.ext fun _ => Hom.ext fun _ => ULift.ext (Subsingleton.elim _ _)
  have : IsIso (map (atEnd unitObject.{u} i)) :=
    ⟨map (still unitObject),congrArg map he,congrArg map (still_end unitObject.{u} i)⟩
  exact (c.triv _).mp ((trivialFibrations _).of_isIso _)

theorem projection (B : Double.{u}) (i : Fin 2) :
    Triv (Sec.var (terminalMap B) (atEnd unitObject i)).map := by
  have ht := unitEnd.{u} i
  unfold Triv at *
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at *
  exact (MorphismProperty.monomorphisms _).rlp.of_isPullback (context _ _).flip ht

theorem startEnd {j : Hom (flat X) B} (hj : Levelwise j) (h : Fib (terminalMap B)) :
    Triv (atEnd B 0) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  exact (c.triv _).mp ((trivialFibrations _).comp_mem _ _
    ((c.triv _).mpr (starts (constLeft hj h))) ((c.triv _).mpr (projection B 0)))

theorem lastEnd {j : Hom (flat X) B} (hj : Levelwise j) (h : Fib (terminalMap B)) :
    Triv (atEnd B 1) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have hv := ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (projection B 1))).1
  have hf : Fibration (map (atEnd B 1)) := (c.fib _).mpr
    (isReedyFibration_comp (finish_fib h) ((c.fib _).mp hv))
  have := ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (startEnd hj h))).2
  have e (i : Fin 2) : map (still B) ≫ map (atEnd B i) = 𝟙 _ :=
    congrArg map (still_end _ i)
  have := weakEquivalence_of_postcomp_of_fac (e 0)
  have := weakEquivalence_of_precomp_of_fac (e 1)
  exact (c.triv _).mp (mem_trivialFibrations _)

end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
