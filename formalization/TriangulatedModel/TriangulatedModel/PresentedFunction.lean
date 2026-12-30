import TriangulatedModel.ProductTag

/-!
# Presentation of split function spaces by slice exponentials

Two families may be displayed using any pullback of their names.
The slice exponential of these displays presents the split function
type. Evaluation commutes with the two classification maps.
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



namespace Context
open Universe.Split
variable {Γ Δ : Cubes.{u}} {A B : Family Γ} {S T : Over Γ}

abbrev arrow (A B : Family Γ) := A.pi (B.pull A.projection)

structure Presents (A : Family Γ) (S : Over Γ) where
  coord : S.left ⟶ A.d.E
  square : IsPullback coord S.hom A.d.p A.name

namespace Presents
variable (a : Presents A S) (b : Presents B T)

def toTotal : S.left ≅ A.total := a.square.flip.isoPullback

@[reassoc] theorem projection : a.toTotal.hom ≫ A.projection = S.hom :=
  a.square.flip.isoPullback_hom_fst

@[reassoc] theorem value : a.toTotal.hom ≫ A.coord = a.coord :=
  a.square.flip.isoPullback_hom_snd

abbrev input (a : Presents A S) (B : Family Γ) := a.toTotal.hom ≫ A.input (B.pull A.projection)

theorem input_square (a : Presents A S) (B : Family Γ) :
    IsPullback (a.input B) S.hom (Display.input A.d B.d) (arrow A B).name := by
  have r : IsPullback a.toTotal.hom S.hom A.projection (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨a.projection.trans (Category.comp_id _).symm⟩
  have h := r.paste_horiz (A.input_square (B.pull A.projection))
  rw [Category.id_comp] at h
  exact h

theorem input_name (a : Presents A S) (B : Family Γ) :
    a.input B ≫ Display.read A.d B.d = S.hom ≫ B.name := by
  refine Eq.trans (Category.assoc _ _ _) ?_
  exact (congrArg (a.toTotal.hom ≫ ·) (A.input_read (B.pull A.projection))).trans
    (a.projection_assoc _)

abbrev outDomain (S T : Over Γ) := pullback.snd T.hom S.hom

def output : pullback T.hom S.hom ⟶ pullback (Display.read A.d B.d) B.d.p :=
  pullback.lift (outDomain S T ≫ a.input B) (pullback.fst _ _ ≫ b.coord)
    (by rw [Category.assoc,a.input_name,Category.assoc,b.square.w,
      ← Category.assoc,← Category.assoc (pullback.fst _ _)]
        exact congrArg (· ≫ B.name) pullback.condition.symm)

theorem output_square :
    IsPullback (a.output b) (outDomain S T) (Display.output A.d B.d) (a.input B) := by
  refine IsPullback.of_right ?_ (show a.output b ≫ Display.output A.d B.d =
    outDomain S T ≫ a.input B from pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback _ _).flip
  change IsPullback (a.output b ≫ Display.result A.d B.d) _ _ _
  rw [show a.output b ≫ Display.result A.d B.d = pullback.fst _ _ ≫ b.coord
    from pullback.lift_snd _ _ _,a.input_name]
  exact (IsPullback.of_hasPullback _ _).paste_horiz b.square

def function : Presents (arrow A B) (maps S T) :=
  ⟨Products.comparison (a.input_square B) (a.output_square b),Products.comparison_square _ _⟩

theorem evaluate :
    Products.compareArg (a.input_square B) (a.output_square b) ≫
      A.evaluate (B.pull A.projection) ≫ Display.result A.d B.d =
      (ev S T).left ≫ b.coord := by
  have w : Products.compareArg (a.input_square B) (a.output_square b) ≫
      A.evaluate (B.pull A.projection) =
      Products.ev S.hom (outDomain S T) ≫ a.output b :=
    Products.compareArg_ev _ _
  rw [← Category.assoc,w,Category.assoc]
  rw [show a.output b ≫ Display.result A.d B.d = pullback.fst _ _ ≫ b.coord
    from pullback.lift_snd _ _ _]
  rw [← Category.assoc]
  have h : Products.ev S.hom (outDomain S T) ≫ pullback.fst T.hom S.hom = (ev S T).left := by
    let P := (Over.pullback S.hom).obj T
    have h₁ : Products.ev S.hom (outDomain S T) =
        ((Products.adj S.hom).counit.app P).left := by
      change (((Products.adj S.hom).homEquiv _ P).symm (𝟙 _)).left = _
      rw [Adjunction.homEquiv_counit,CategoryTheory.Functor.map_id,Category.id_comp]
    rw [h₁]
    rfl
  exact congrArg (· ≫ b.coord) h

end Presents
end Context
end RSTT.Triangulated
