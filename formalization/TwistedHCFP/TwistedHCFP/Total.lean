import TwistedTransfer.Classifier
import GrothSyntax.Maps

/-! Unstraightening through the projection from the interpreted dependent sum. -/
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
namespace Total
open Simplicial.Transfer Simplicial.Transfer.Reedy Simplicial.Split.Groth
open Simplicial.Split.Parameter

/-- The zero row of the first projection from Σ (X : Spaces), El X.
Use the comparison of the comprehension of the first type with Spaces
to express the projection on the same base as the external classifier. -/
abbrev projection :
    rowZero.obj (obj (Groth.total universeInput.{u} Simplicial.Split.terminal).total) ⟶ codes.{u} :=
  rowZero.map (map ((SumIso.object universeInput).hom.comp
    (Telescope.firstPoint (SumIso.X universeInput) (SumIso.El universeInput))))

def chart : Over.mk projection.{u} ≅ Over.mk family.{u} := by
  let e := SumIso.totalIso universeInput.{u}
  let i : obj (Groth.total universeInput.{u} Simplicial.Split.terminal).total ≅ obj universeInput.{u}.E := {
    hom := map e.hom
    inv := map e.inv
    hom_inv_id := by ext m n x; exact e.left x
    inv_hom_id := by ext m n x; exact e.right x }
  exact Over.isoMk (rowZero.mapIso i)
    ((rowZero.map_comp _ _).symm.trans
      (congrArg (fun f => rowZero.map (map f)) (SumIso.over universeInput)))

variable {T : SSet.{u+1}}

/-- Pullback along the actual code of an arbitrary diagram of spaces. -/
def unstraighten (F : T ⟶ spaces.{u}) :
    (Over.pullback (F ≫ encodeSpaces)).obj (Over.mk projection) ≅ spec F :=
  (Over.pullback _).mapIso chart ≪≫ (encodeAt F).symm

theorem decoded (a : T ⟶ codes.{u}) :
    Rel ((Over.pullback a).obj (Over.mk projection)) (spec (a ≫ decodeSpaces)) :=
  (Rel.iso ((Over.pullback a).mapIso chart)).trans (genericFamilyAt a)

/-- The same family for the two-variable classifying code. -/
theorem subdivision (A : SSet.{u}) [A.Quasicategory] :
    Rel (familyOver A) ((Over.pullback (homCode A)).obj
      (Over.mk projection)) :=
  (realizes A).trans (Rel.iso ((Over.pullback _).mapIso chart).symm)

end Total
end
end RSTT.TwistedTransfer
