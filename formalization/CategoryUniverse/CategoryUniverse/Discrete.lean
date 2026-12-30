import CategoryUniverse.Hom
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-! The whole fixed-endpoint display is a groupoidal complete Segal space. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open GroupoidAxes
open scoped SSet.modelCategoryQuillen
namespace Interval

private theorem point : IsCompleteSegalSpaceSpec (Reedy.obj unitObject.{u}) := by
  have t := terminalObj.{u}
  have r : ∀ {K L : BisimplicialSet.{u}} (i : K ⟶ L),
      IsReedyTrivialFibration ((pre i).app (Reedy.obj unitObject)) := by
    intro K L i
    have : IsIso ((pre i).app (Reedy.obj unitObject)) :=
      isIso_of_isTerminal (t.isTerminalObj (ihom L) _) (t.isTerminalObj (ihom K) _) _
    rw [isReedyTrivialFibration_iff_rlp_monomorphisms]
    intro A B j _
    infer_instance
  exact (a25 _).mpr ⟨(isReedyFibration_iff_isReedyFibrant_of_isTerminal t (𝟙 _)).mp
    (isReedyFibration_of_isIso _),r _,r _⟩

private theorem product {A : Double.{u}} (h : IsCompleteSegalSpaceSpec (Reedy.obj A)) :
    IsCompleteSegalSpaceSpec (Reedy.obj (Double.prod A A)) := by
  let p := terminalMap A
  let i : Reedy.obj (Double.prod A A) ≅ Reedy.obj (Sec.context p p) :=
    { hom := Reedy.map (Sec.extend (Simplicial.Families.snd A A)
        (p:=p) (a:=p) ⟨Simplicial.Families.fst A A,rfl⟩)
      inv := Reedy.map (pair (Sec.var p p).map (Sec.drop p p))
      hom_inv_id := rfl
      inv_hom_id := rfl }
  exact of_iso i (isCompleteSegalSpaceSpec_of_isPullback (Reedy.context p p)
    ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr h.1.1)
    h point h)

variable (a b : Val category.{u})

theorem complete : IsCompleteSegalSpaceSpec (Reedy.obj (fixed a b).total) :=
  isCompleteSegalSpaceSpec_of_isPullback (Reedy.context pi (pair a.map b.map)) arrow_fib
    (of_iso (Reedy.expIso (standard 1) codes) (Exponent.complete _
      (Categories.complete _))) (product (Categories.complete _)) point

theorem space : GroupoidalCSS (Reedy.obj (fixed a b).total) := by
  have k : (cylinderMappingFiber (vertexOf a) (vertexOf b)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have j : (arrows a b).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (comparison a b).hom
  exact (Groupoidal.theorem1010 (complete a b).1.1).mp (Groupoidal.discrete (complete a b) j)

end Interval
end
end RSTT.CategoryUniverse
