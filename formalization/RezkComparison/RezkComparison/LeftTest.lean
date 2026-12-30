import RezkComparison.Columns
import RezkComparison.Ambient
import Reedy.Left

/-! A geometric counterpart of §10.10 for arbitrary Reedy fibrant
simplicial spaces. The hypothesis on the zero row uses the ordinary
homotopy category of the horizontal simplicial set. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

open MonoidalCategory MonoidalClosed MorphismProperty
open RSTT.Simplicial.Transfer.Reedy Ambient
open scoped SSet.modelCategoryQuillen

namespace Groupoidal

variable {W : BisimplicialSet.{u}}

/-- The geometric version of contractible arrows out of each object. -/
def DiscreteTest (W : BisimplicialSet.{u}) :=
  IsReedyTrivialFibration (restrict W Weight.src)

theorem leftHorns (hr : IsReedyFibrant W) (hd : DiscreteTest W)
    {n : ℕ} (i : Fin (n + 2)) (hi : i < Fin.last (n + 1)) :
    (monomorphisms SSet).rlp (horizontalRestriction W (SSet.horn (n+1) i).ι) := by
  let p := terminal.from W
  let s := Functor.PullbackObjObj.ofIsTerminal internalHom
    (verticallyDiscrete.map endpoint) p terminalIsTerminal
  have hp := (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal p).mpr hr
  have v : ∀ n, Good p (horizontalInitialVertex n) := initial_tests s hd
  have c : ∀ ⦃X Y Z : SSet.{u}⦄ (i : X ⟶ Y) (j : Y ⟶ Z), [Mono j] →
      Good p i → Good p (i ≫ j) → Good p j :=
    fun _ _ _ i j _ => good_cancel hp i j
  apply (terminal_good W _).mp
  obtain ⟨Q,e⟩ := good_llp p
  rw [e] at v c ⊢
  exact LeftHorns.left Q.llp v c i hi

theorem segal (hr : IsReedyFibrant W) (hd : DiscreteTest W) : IsSegalSpace W := by
  refine ⟨hr, fun n i _ hi => ?_⟩
  rw [← SSet.rlp_monomorphisms]
  exact leftHorns hr hd (n := n+1) i hi

theorem rowKan (hr : IsReedyFibrant W) (hd : DiscreteTest W) : (rowZero.obj W).KanComplex := by
  let i := (boundary.{u} 0).ι
  let p := horizontalRestriction (transposeSimplicialSpace W) i
  have hp : leftFibrations p := by
    rintro _ _ _ ⟨j,hj⟩
    exact (horizontalRestriction_hasLiftingProperty_iff_transpose W _ i).mp
      (leftHorns hr hd j hj i inferInstance)
  let e := (matchingObjectZeroTerminal (transposeSimplicialSpace W)).uniqueUpToIso terminalIsTerminal
  have h : leftFibrations (terminal.from (column W Δ[0])) := by
    rw [show terminal.from (column W Δ[0]) = p ≫ e.hom from terminalIsTerminal.hom_ext _ _]
    exact (leftFibrations.cancel_right_of_respectsIso _ e.hom).mpr hp
  let : (column W Δ[0]).KanComplex := (leftFibrations_terminal_iff_kanComplex _).mp h
  let f := (horizontalWeightedLimitStdSimplex (transposeSimplicialSpace W) 0).inv
  let : HomotopicalAlgebra.Fibration f := inferInstance
  exact HomotopicalAlgebra.isFibrant_of_fibration f

end Groupoidal

end
end RSTT.RezkComparison
