import Reedy.Left
import ReedyModel.Square
import ReedyModel.Structure
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import HigherToposTheory.Chapter1.HomotopyPullback

/-! The square underlying A.28, with evaluation landing in the power
by a point. The chosen representative keeps the two exponentials in the
same closed structure. -/
open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

open HomotopicalAlgebra MonoidalClosed

abbrev point := verticallyDiscrete.obj (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0))
abbrev line := verticallyDiscrete.obj (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1))
abbrev ev₀ (A : BisimplicialSet.{u}) := (pre (verticallyDiscrete.map endpoint)).app A

theorem a28 {E A : BisimplicialSet.{u}} (p : E ⟶ A) :
    CommSq (ev₀ E) ((ihom line).map p) ((ihom point).map p) (ev₀ A) :=
  ⟨((pre (verticallyDiscrete.map endpoint)).naturality p).symm⟩

variable [ModelCategory BisimplicialSet.{u}]
  (fib : ∀ ⦃E A : BisimplicialSet.{u}⦄ (p : E ⟶ A), Fibration p ↔ IsReedyFibration p)

include fib in
theorem evaluation_fib {A : BisimplicialSet.{u}} (ha : IsReedyFibrant A) :
    Fibration (ev₀ A) ∧ IsFibrant ((ihom point).obj A) := by
  let t := terminal.from A
  have h := (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal t).mpr ha
  have ht : IsTerminal ((ihom point).obj (⊤_ BisimplicialSet.{u})) :=
    terminalIsTerminal.isTerminalObj (ihom point) _
  refine ⟨(fib _).mpr ?_, (isFibrant_iff_of_isTerminal ((ihom point).map t) ht).mpr
    ((fib _).mpr (isReedyFibration_ihom_verticallyDiscrete_map h _))⟩
  exact isReedyFibration_verticallyDiscreteLeibnizCotensor endpoint h
    (Functor.PullbackObjObj.ofIsTerminal internalHom (verticallyDiscrete.map endpoint)
      t terminalIsTerminal)

variable (triv : ∀ ⦃E A : BisimplicialSet.{u}⦄ (p : E ⟶ A),
    trivialFibrations _ p ↔ IsReedyTrivialFibration p)

include fib triv in
theorem homotopy_left {E A : BisimplicialSet.{u}} (p : E ⟶ A)
    (ha : IsReedyFibrant A) (hp : IsReedyFibration p) :
    HigherToposTheory.IsHomotopyPullback (a28 p) ↔ IsReedyLeftFibration p := by
  obtain ⟨hq,ht⟩ := evaluation_fib fib ha
  let s := endpointCorner p
  have hf : Fibration ((ihom point).map p) := (fib _).mpr
    (isReedyFibration_ihom_verticallyDiscrete_map hp _)
  have hd : Fibration s.π := (fib _).mpr
    (isReedyFibration_verticallyDiscreteLeibnizCotensor endpoint hp s)
  exact (homotopy_iff (a28 p) s.isPullback s.π_fst s.π_snd).trans
    ((triv _).trans (left_iff hp s).symm)

end
end RSTT.Simplicial.Transfer.Reedy
