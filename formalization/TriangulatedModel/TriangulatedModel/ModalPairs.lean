import TriangulatedModel.StablePaths
import TriangulatedModel.TinyCodes

/-!
# Pairs of modal endpoints

The two endpoints live in a replacement of the modal display.
The map from the modal image of the pair context to the new pair
context is a weak equivalence. Replace the second endpoint using
rowwise fibrancy, then use right properness for the first.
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


namespace Modal.Paths

open Universe.Split
open Identity

variable {F : Cubes.{u} ⥤ Cubes.{u}} [F.IsRightAdjoint]
    {E B : Cubes.{u}} (p : E ⟶ B) (Q : Replacement (Over.mk (F.map p)))


def pairIso : F.obj (pullback p p) ≅ pullback (F.map p) (F.map p) :=
  ((IsPullback.of_hasPullback p p).map F).isoPullback

def endpoints : F.obj (pullback p p) ⟶ pullback Q.q.hom Q.q.hom :=
  (pairIso (F := F) p).hom ≫ ((act Q.i).app (Over.mk (F.map p))).left ≫ changeBase Q.i Q.q

theorem first_endpoint :
    endpoints p Q ≫ Identity.left Q.q.hom = F.map (Identity.left p) ≫ Q.i.left := by
  rw [endpoints,Category.assoc,Category.assoc]
  refine (congrArg ((pairIso (F := F) p).hom ≫ ·)
    (congrArg (((act Q.i).app (Over.mk (F.map p))).left ≫ ·)
      (change_first Q.i Q.q))).trans ?_
  rw [← Category.assoc, ← Category.assoc]
  rw [Category.assoc _ _ (first _ _),act_first]
  exact congrArg (· ≫ Q.i.left) ((IsPullback.of_hasPullback p p).map F).isoPullback_hom_fst

theorem second_endpoint :
    endpoints p Q ≫ Identity.right Q.q.hom = F.map (Identity.right p) ≫ Q.i.left := by
  rw [endpoints,Category.assoc,Category.assoc]
  refine (congrArg ((pairIso (F := F) p).hom ≫ ·)
    (congrArg (((act Q.i).app (Over.mk (F.map p))).left ≫ ·)
      (change_second Q.i Q.q))).trans ?_
  rw [act_second,← Category.assoc]
  exact congrArg (· ≫ Q.i.left) ((IsPullback.of_hasPullback p p).map F).isoPullback_hom_snd

theorem diagonal :
    F.map (Identity.diagonal p) ≫ endpoints p Q = Q.i.left ≫ Identity.diagonal Q.q.hom := by
  apply pullback.hom_ext
  · change _ ≫ Identity.left Q.q.hom = _ ≫ Identity.left Q.q.hom
    rw [Category.assoc,first_endpoint,← Category.assoc,← F.map_comp,diagonal_left,
      F.map_id,Category.id_comp,Category.assoc,diagonal_left,Category.comp_id]
  · change _ ≫ Identity.right Q.q.hom = _ ≫ Identity.right Q.q.hom
    rw [Category.assoc,second_endpoint,← Category.assoc,← F.map_comp,diagonal_right,
      F.map_id,Category.id_comp,Category.assoc,diagonal_right,Category.comp_id]

theorem endpoints_weak (h : Stable F) [hp : Fibration p] : WeakEquivalence (endpoints p Q) := by
  have w := Universe.Split.trivial Q.i (Over.mk (F.map p))
    (h.rows p (fun j => Rows.component p hp j)) (row_q Q)
  have := ((mem_trivialCofibrations_iff _).mp w).2
  have c : Fibration (first Q.q Q.q) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback _ _).flip (mem_fibrations Q.q.hom))
  have : WeakEquivalence (changeBase Q.i Q.q) :=
    (isRightProper_iff _).mp proper (change_square Q.i Q.q) c Q.weak
  unfold endpoints
  infer_instance

end Modal.Paths
end RSTT.Triangulated
