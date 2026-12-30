import TwistedHCFP.Classification

/-! The horizontal projection as an actual family on the lifted row. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.TwistedTransfer
open YonedaBridge
open Simplicial.SpaceBridge Simplicial.Split Simplicial.Split.Representable
open MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

abbrev horizontalFamily (X : BisimplicialSet.{u}) :=
  (Over.pullback (input (rowZero.obj X))).obj
    (Over.mk (U.map (rowZero.map (projection X) ≫ (rowBase X).hom)))

theorem horizontal_eq (X : BisimplicialSet.{u}) :
    horizontalFamily X = familyOver (rowZero.obj X) := by
  unfold horizontalFamily
  rw [row_compare]

/-- Straightening the projection on the row and decoding its chosen code.
Only the Segal condition is needed. -/
theorem horizontalRealizes (X : BisimplicialSet.{u}) (h : IsSegalSpace X) :
    Rel (horizontalFamily X) (genericAt (homCode (rowZero.obj X))) := by
  let : (rowZero.obj X).Quasicategory := h.quasicategory_rowZero
  rw [horizontal_eq]
  exact realizes _

theorem horizontalHom (X : BisimplicialSet.{u}) (h : IsSegalSpace X) :
    Rel (horizontalFamily X) (spec (homDiagram (rowZero.obj X))) := by
  let : (rowZero.obj X).Quasicategory := h.quasicategory_rowZero
  rw [horizontal_eq]
  exact comparisonOver (classifiedByHom _)

/-- Restrict the subdivision of the horizontal opposite at the parameter a.
The comparison can be pulled back along every test map. -/
theorem horizontalRepresentable {X : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) :
    Rel (Pair.overBase a) ((Over.pullback (Fixed.atObject (Pair.opVertex a))).obj
      (horizontalFamily (rev X))) := by
  rw [horizontal_eq]
  exact representable hx a

end
end RSTT.TwistedTransfer
