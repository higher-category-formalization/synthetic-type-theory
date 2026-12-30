import TriangulatedModel.Products

/-!
# Relative powers with a rowwise fibrant domain

The left adjoint takes a parameter object to its product with the
argument object in the slice, and then forgets the map to the base.
Its right adjoint sends an injective fibration to a map in the slice
whose underlying arrow is again an injective fibration.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

namespace RowProducts
open Universe.Split
variable {B X Y : Cubes.{u}} (p : Over B)

abbrev tensor := product p ⋙ Over.forget B
abbrev space := Over.star B ⋙ power p

def adjoint : tensor p ⊣ space p := (adj p).comp (Over.forgetAdjStar B)

variable {x y : Over B}

theorem preserves (hp : Universe.RowFib p.hom) (j : x ⟶ y)
    (h : trivialCofibrations _ j.left) : trivialCofibrations _ ((tensor p).map j) := by
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp h
  have := (cof_iff _).mp c
  refine (mem_trivialCofibrations_iff _).mpr
    ⟨(cof_iff _).mpr ((change_square j p).mono_snd_of_mono),?_⟩
  rw [TinyInterval.Derived.weak_iff]
  intro d
  have hd : Fibration ((first y p).app d) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      ((IsPullback.of_hasPullback y.hom p.hom).flip.app d) ((fibration_iff _).mp (hp d)))
  exact (isRightProper_iff _).mp KanModelStructure.rightProper
    ((change_square j p).app d) hd ((TinyInterval.Derived.weak_iff _).mp w d)

theorem fibration (hp : Universe.RowFib p.hom) (g : X ⟶ Y) [Fibration g] :
    Fibration ((space p).map g).left := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro A C i hi
  constructor
  intro a c sq
  let u := (space p).map g
  let f : Over.mk (c ≫ ((space p).obj Y).hom) ⟶ (space p).obj Y := Over.homMk c rfl
  let j : Over.mk (a ≫ ((space p).obj X).hom) ⟶ Over.mk (c ≫ ((space p).obj Y).hom) :=
    Over.homMk i (by
      change i ≫ c ≫ ((space p).obj Y).hom = a ≫ ((space p).obj X).hom
      rw [← Category.assoc,← sq.w,Category.assoc,Over.w])
  let d : Over.mk (a ≫ ((space p).obj X).hom) ⟶ (space p).obj X := Over.homMk a rfl
  have e : CommSq d j u f := ⟨Over.OverMorphism.ext sq.w⟩
  have : HasLiftingProperty j u := ((adjoint p).hasLiftingProperty_iff j g).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _ (preserves p hp j hi) (mem_fibrations g))
  exact CommSq.HasLift.mk' ⟨e.lift.left,congrArg (fun t => Over.Hom.left t) e.fac_left,
    congrArg (fun t => Over.Hom.left t) e.fac_right⟩

end RowProducts
end RSTT.Triangulated.Context
