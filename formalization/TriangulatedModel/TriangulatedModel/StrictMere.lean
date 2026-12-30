import TriangulatedModel.StrictPointTest

/-!
# Propositionality of invertibility evidence

An internal witness type is mere if a section after any
substitution makes the substituted display trivial. This
criterion applies to every display presenting the internal
invertibility predicate and uses no global section.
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
open ModeAction
namespace StrictFlat

namespace World.Closed
open MonoidalCategory


variable {X : Cubes.{u}} (D : Family X)

theorem mere_of_local
    (h : ∀ {Y : Cubes.{u}} (x : Y ⟶ X), (D.pull x).Value →
      trivialFibrations _ (D.pull x).projection) :
    Mere D := by
  have a : trivialFibrations _ (pullback.fst D.name (Truncation.mere D.d.p).hom) := by
    apply Products.pulled_trivial
    apply Products.pulled_trivial
    apply Contracts.extend_endpoint D.d.p D.coord D.square.w
    exact h D.projection ⟨D.coord,D.square.w⟩
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp a
  have : Cofibration (initial.to X) := (cof_iff _).mpr inferInstance
  have s : CommSq (initial.to _) (initial.to X)
      (pullback.fst D.name (Truncation.mere D.d.p).hom) (𝟙 X) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨s.lift ≫ pullback.snd _ _,by
    rw [Category.assoc,← pullback.condition,← Category.assoc,s.fac_right,Category.id_comp]⟩

variable {B : Cubes.{u}} {S T : Over B} [Fibration S.hom] [Fibration T.hom]
    (f : S ⟶ T) {a : X ⟶ B} {k : D.total ⟶ Fibers.isEquiv f}

theorem mere_of_equiv (s : IsPullback k D.projection (Fibers.proof f) a) :
    Mere D := by
  apply mere_of_local
  intro Y x u
  have z : IsPullback ((D.pull x).coord) (D.pull x).projection D.d.p (x ≫ D.name) :=
    (D.pull x).square
  have b : IsPullback (D.lift x) (D.pull x).projection D.projection x :=
    IsPullback.of_right (by rw [D.lift_coord]; exact z) (D.lift_projection x) D.square
  have w := b.paste_horiz s
  have h := (Fibers.detects f (x ≫ a)).mp
    ⟨D.pair x u ≫ k,by
      rw [Category.assoc,s.w,D.pair_projection_assoc]⟩
  have := (mem_trivialFibrations_iff _).mp (Fibers.unique f _ h) |>.2
  exact (mem_trivialFibrations_iff _).mpr ⟨inferInstance,by
    rw [← w.flip.isoPullback_hom_fst]
    infer_instance⟩

end World.Closed
end StrictFlat
end Context
end RSTT.Triangulated
