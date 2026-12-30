import RepresentableYoneda.Faces

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open ReedySliceRestriction YonedaArrowComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Split.Representable
open VerticalSlice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}
open LeanFormalizations.Quasicategories
variable (a b c : Vertex X)

/-- The zero row of the HCFP join family is the quasicategorical
point undercategory, including its projection and identity. -/
abbrev source := vertexInColumn X a (op ⦋0⦌)

theorem source_eq : source a = a := by
  unfold source vertexInColumn
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 ⦋0⦌),op_id,CategoryTheory.Functor.map_id]
  rfl

abbrev base (X : BisimplicialSet.{u}) := rowZero.obj X

def rowIso : rowZero.obj (R a) ≅
    joinExtensions (SSet.const (source a) : (Δ[0] : SSet.{u}) ⟶ base (X := X)) := Iso.refl _

theorem row_proj : (rowIso a).hom ≫ joinExtensionsProjection _ = rowZero.map (rep a) :=
  Category.id_comp _

theorem row_unit : (rowIso a).hom.app (op ⦋0⦌) (covariantRepresentableIdentity X a) =
    pointUndercategoryIdentity (source a) := rfl

theorem row_category (h : IsCompleteSegalSpaceSpec X) :
    (base (X := X)).Quasicategory := h.1.quasicategory_rowZero

end
end RSTT.Simplicial.Split.Representable
