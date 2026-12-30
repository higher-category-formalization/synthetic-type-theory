import TriangulatedModel.TriangleNerve

/-! # The universal triangle is the constant family of represented two-simplices -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable (X : Cubes.{u})

def simplex : (triangle X).total ⟶ twoSimplex := rank (topMap X) (bottomMap X)

theorem triangle_le : meet (bottomMap X) (topMap X) = bottomMap X := by
  rw [← top_forget,← bottom_forget,ordered_meet]

theorem triangle_join : join (topMap X) (bottomMap X) = topMap X := by
  have e := (meetComm _ _).trans (triangle_le X)
  exact (congrArg (join (topMap X)) e.symm).trans (joinAbsorb _ _)

@[reassoc] theorem simplex_high : simplex X ≫ upper = topMap X := by
  rw [simplex,rank_first,triangle_join]

@[reassoc] theorem simplex_low : simplex X ≫ lowerCut = bottomMap X := by
  rw [simplex,rank_second,meetComm,triangle_le]

variable {X} {Y : Cubes.{u}}

theorem triangle_ext {p q : Y ⟶ (triangle X).total} (e : p ≫ simplex X = q ≫ simplex X)
    (b : p ≫ (triangle X).projection = q ≫ (triangle X).projection) : p = q := by
  apply (cancel_mono (forget X)).mp
  apply square_ext
  · rw [Category.assoc,Category.assoc,forget_base,b]
  · rw [Category.assoc,Category.assoc,top_forget,← simplex_high,
      ← Category.assoc p,e,Category.assoc]
  · rw [Category.assoc,Category.assoc,bottom_forget,← simplex_low,
      ← Category.assoc p,e,Category.assoc]

def trianglePair (f : Y ⟶ X) (t : Y ⟶ twoSimplex) : Y ⟶ (triangle X).total :=
  point f (t ≫ upper) (t ≫ lowerCut) ≫ interpreted X

@[reassoc] theorem trianglePair_proj (f : Y ⟶ X) (t : Y ⟶ twoSimplex) :
    trianglePair f t ≫ (triangle X).projection = f := by
  rw [trianglePair,Category.assoc,interpreted_sort,sort_base,point_base]

@[reassoc] theorem trianglePair_simplex (f : Y ⟶ X) (t : Y ⟶ twoSimplex) :
    trianglePair f t ≫ simplex X = t := by
  have l : meet (t ≫ upper) (t ≫ lowerCut) = t ≫ lowerCut := by
    rw [meetComm,← meet_pull,ordered_cuts]
  apply cuts_ext
  · rw [Category.assoc,simplex_high,trianglePair,Category.assoc,higher,join_pull,point_left,point_right]
    exact (congrArg (join (t ≫ upper)) l.symm).trans (joinAbsorb _ _)
  · rw [Category.assoc,simplex_low,trianglePair,Category.assoc,lower,meet_pull,point_left,point_right,l]

theorem simplex_square (X : Cubes.{u}) :
    IsPullback (simplex X) (triangle X).projection (terminal.from twoSimplex) (terminal.from X) := by
  refine IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_
  · intro T a b l r
    exact triangle_ext l r
  · intro T t x _
    exact ⟨trianglePair x t,trianglePair_simplex _ _,trianglePair_proj _ _⟩

open MonoidalCategory CartesianMonoidalCategory

def simplexIso (X : Cubes.{u}) : (triangle X).total ≅ X ⊗ twoSimplex where
  hom := lift (triangle X).projection (simplex X)
  inv := trianglePair (fst _ _) (snd _ _)
  hom_inv_id := by
    apply triangle_ext
    · rw [Category.assoc,trianglePair_simplex,lift_snd,Category.id_comp]
    · rw [Category.assoc,trianglePair_proj,lift_fst,Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,trianglePair_proj,Category.id_comp]
    · rw [Category.assoc,lift_snd,trianglePair_simplex,Category.id_comp]

end A2
end RSTT.Triangulated.Context
