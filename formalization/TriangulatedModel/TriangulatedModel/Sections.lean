import TriangulatedModel.Quillen

/-!
# The dependent tiny adjunction on spaces of sections

A section space is the actual fiber of the flat mapping object.
The comparison is an isomorphism of simplicial sets over all
vertical parameters. For a fibrant display these fibers are Kan.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

open MonoidalCategory

variable {X B E : Cubes.{u}}

def vertex (b : X ⟶ B) : 𝟙_ SSet.{u} ⟶ (mapping X).obj B :=
  family X B _ ((ρ_ X).hom ≫ b)

theorem vertex_post {Z : Cubes.{u}} (b : X ⟶ B) (g : B ⟶ Z) :
    vertex b ≫ (mapping X).map g = vertex (b ≫ g) := by
  exact ((parameters X).homEquiv_naturality_right ((ρ_ X).hom ≫ b) g).symm.trans
    (congrArg (family X Z _) (Category.assoc _ _ _))

abbrev sections (p : E ⟶ B) (b : X ⟶ B) : SSet.{u} :=
  pullback ((mapping X).map p) (vertex b)

theorem sections_kan (p : E ⟶ B) (b : X ⟶ B) [Fibration p] :
    (sections p b).KanComplex := by
  let f := (mapping X).map p
  have : Fibration f := mapping_fibration X p
  have t : IsTerminal (𝟙_ SSet.{u}) := CartesianMonoidalCategory.isTerminalTensorUnit
  exact (isFibrant_iff_of_isTerminal (pullback.snd f (vertex b)) t).mpr
    ((fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback f (vertex b)) (mem_fibrations f)))

variable (n : ℕ) (p : E ⟶ (Tiny.P n).obj B) (b : X ⟶ B)

theorem transpose_vertex :
    vertex b ≫ (mapping X).map ((Tiny.adj n).unit.app B) ≫
      (transpose X n).hom.app ((Tiny.P n).obj B) =
    vertex ((Tiny.P n).map b) := by
  rw [← Category.assoc, vertex_post]
  unfold vertex
  erw [transpose_counit X ((Tiny.P n).obj B) n ((ρ_ X).hom ≫ b ≫ (Tiny.adj n).unit.app B)]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Adjunction.left_triangle_components, Category.comp_id]
  rfl

private theorem section_square :
    IsPullback
      (pullback.fst ((mapping X).map (Tiny.witness n p)) (vertex b) ≫
        (mapping X).map (pullback.fst _ _) ≫ (transpose X n).hom.app E)
      (pullback.snd ((mapping X).map (Tiny.witness n p)) (vertex b))
      ((mapping ((Tiny.P n).obj X)).map p)
      (vertex ((Tiny.P n).map b)) := by
  let := (parameters X).isRightAdjoint
  let s := IsPullback.of_hasPullback ((mapping X).map (Tiny.witness n p)) (vertex b)
  let t := (IsPullback.of_hasPullback ((Tiny.R n).map p) ((Tiny.adj n).unit.app B)).map (mapping X)
  refine (s.paste_horiz t).of_iso (Iso.refl _) ((transpose X n).app E) (Iso.refl _)
    ((transpose X n).app _) ?_ ?_ ?_ ?_
  · exact (Category.assoc _ _ _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (transpose X n).hom.naturality p
  · exact (Category.assoc _ _ _).trans
      ((transpose_vertex n b).trans (Category.id_comp _).symm)

/-- The comparison acts on the Kan complexes of dependent witnesses. -/
def dependentTranspose :
    sections (Tiny.witness n p) b ≅ sections p ((Tiny.P n).map b) :=
  (section_square n p b).isoPullback

@[reassoc]
theorem dependentTranspose_forget :
    (dependentTranspose n p b).hom ≫ pullback.fst _ _ =
    pullback.fst ((mapping X).map (Tiny.witness n p)) (vertex b) ≫
        (mapping X).map (pullback.fst _ _) ≫ (transpose X n).hom.app E :=
  (section_square n p b).isoPullback_hom_fst

end RSTT.Triangulated
