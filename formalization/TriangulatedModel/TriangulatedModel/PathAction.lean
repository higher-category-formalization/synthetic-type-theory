import TriangulatedModel.LockedPaths

/-!
# The modal identity comparison on family comprehensions

After reindexing, the comparison is a weak equivalence of the two
actual comprehension spaces over the original context. Its action
on terms agrees with the path induction map and commutes with
substitution.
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

open RSTT.LICS
namespace Context.Locked
open ModeAction Modal.Paths

variable {Γ Δ : Cubes.{u}} (μ : Mode) (A : Family ((lock μ).obj Γ)) (Q : Factor μ A)
    (R : PathFactor μ A) (a b : A.Value)

def sourceMap : (idSource μ A Q a b).total ⟶ (leftPath A.d.p Q).left :=
  pullback.lift ((idSource μ A Q a b).projection ≫ pathName μ A a b)
    (idSource μ A Q a b).coord
      (by rw [Category.assoc,pathName_endpoints]; exact (idSource μ A Q a b).square.w.symm)

theorem sourceMap_first : sourceMap μ A Q a b ≫ (leftPath A.d.p Q).hom =
    (idSource μ A Q a b).projection ≫ pathName μ A a b :=
  pullback.lift_fst _ _ _

theorem sourceMap_second : sourceMap μ A Q a b ≫ toPath A.d.p Q =
    (idSource μ A Q a b).coord := pullback.lift_snd _ _ _

theorem source_square : IsPullback (sourceMap μ A Q a b) (idSource μ A Q a b).projection
    (leftPath A.d.p Q).hom (pathName μ A a b) := by
  refine IsPullback.of_right ?_ (sourceMap_first μ A Q a b)
    (IsPullback.of_hasPullback (Modal.Paths.endpoints A.d.p Q) (Identity.eval Q.q.hom)).flip
  change IsPullback (_ ≫ toPath A.d.p Q) _ _ _
  rw [sourceMap_second,pathName_endpoints]
  exact (idSource μ A Q a b).square

variable (m : Action μ A Q R)

def onPaths : (idSource μ A Q a b).total ⟶ (boxTarget μ A R a b).total :=
  pullback.lift (idSource μ A Q a b).projection (sourceMap μ A Q a b ≫ m.val.left)
    (by change _ = _ ≫ R.q.hom; rw [Category.assoc,Over.w,sourceMap_first]; rfl)

theorem onPaths_coord : onPaths μ A Q R a b m ≫ (boxTarget μ A R a b).coord =
    sourceMap μ A Q a b ≫ m.val.left := pullback.lift_snd _ _ _

theorem onPaths_base : onPaths μ A Q R a b m ≫ (boxTarget μ A R a b).projection =
    (idSource μ A Q a b).projection := pullback.lift_fst _ _ _

theorem onPaths_weak : WeakEquivalence (onPaths μ A Q R a b m) := by
  have := left_fibration A.d.p Q
  have := weak A.d.p Q R (stable μ) m.2
  exact Universe.Split.weak_after_base_change (source_square μ A Q a b)
    (boxTarget μ A R a b).square (Over.w m.val)
    (onPaths_coord μ A Q R a b m) (onPaths_base μ A Q R a b m)

theorem onPaths_graph (t : (idSource μ A Q a b).Value) :
    (idSource μ A Q a b).graph t ≫ onPaths μ A Q R a b m =
    (boxTarget μ A R a b).graph (applyPath μ A Q R a b m t) := by
  apply (boxTarget μ A R a b).square.hom_ext
  · rw [Category.assoc,onPaths_coord,Family.graph_coord,← Category.assoc]
    refine congrArg (· ≫ m.val.left) ?_
    change _ = pathValue μ A Q a b t
    apply pullback.hom_ext (f := Modal.Paths.endpoints A.d.p Q) (g := Identity.eval Q.q.hom)
    · change _ ≫ (leftPath A.d.p Q).hom = _ ≫ (leftPath A.d.p Q).hom
      rw [Category.assoc,sourceMap_first,Family.graph_projection_assoc,pathValue_first]
    · change _ ≫ toPath A.d.p Q = _ ≫ toPath A.d.p Q
      rw [Category.assoc,sourceMap_second,Family.graph_coord,pathValue_second]
  · rw [Category.assoc,onPaths_base,Family.graph_projection,Family.graph_projection]

variable (f : Δ ⟶ Γ)

theorem pathName_subst :
    pathName μ (subst μ A f) (substitute a ((lock μ).map f)) (substitute b ((lock μ).map f)) =
      f ≫ pathName μ A a b := by
  have k := A.identity_pull a b ((lock μ).map f)
  have e := eq_of_heq (Family.mk.inj k).2
  exact (congrArg ((adj μ).homEquiv _ _) e).trans (name_subst μ (A.identity a b) f)

def substPath (t : (idSource μ A Q a b).Value) :
    (idSource μ (subst μ A f) Q (substitute a ((lock μ).map f))
      (substitute b ((lock μ).map f))).Value :=
  ⟨f ≫ t.val,by
    have e := pathName_endpoints μ (subst μ A f) Q
      (substitute a ((lock μ).map f)) (substitute b ((lock μ).map f))
    rw [pathName_subst,Category.assoc] at e
    refine Eq.trans ?_ e
    change (_ ≫ _) ≫ (idSource μ A Q a b).d.p = _ ≫ pathName μ A a b ≫ Modal.Paths.endpoints A.d.p Q
    rw [Category.assoc,t.2,pathName_endpoints]⟩

theorem applyPath_subst (t : (idSource μ A Q a b).Value)
    (s : (idSource μ (subst μ A f) Q (substitute a ((lock μ).map f))
      (substitute b ((lock μ).map f))).Value) (e : s.val = f ≫ t.val) :
    (applyPath μ (subst μ A f) Q R _ _ m s).val =
      f ≫ (applyPath μ A Q R a b m t).val := by
  change pathValue _ _ _ _ _ s ≫ m.val.left = _ ≫ pathValue _ _ _ _ _ t ≫ m.val.left
  rw [← Category.assoc]
  refine congrArg (· ≫ m.val.left) ?_
  apply pullback.hom_ext (f := Modal.Paths.endpoints A.d.p Q) (g := Identity.eval Q.q.hom)
  · change _ ≫ (leftPath A.d.p Q).hom = _ ≫ (leftPath A.d.p Q).hom
    rw [Category.assoc,pathValue_first]
    exact (pathValue_first μ (subst μ A f) Q _ _ s).trans (pathName_subst μ A a b f)
  · change _ ≫ toPath A.d.p Q = _ ≫ toPath A.d.p Q
    rw [Category.assoc,pathValue_second]
    exact (pathValue_second μ (subst μ A f) Q _ _ s).trans e

theorem applyPath_pull (t : (idSource μ A Q a b).Value) :
    (applyPath μ (subst μ A f) Q R _ _ m (substPath μ A Q a b f t)).val =
      f ≫ (applyPath μ A Q R a b m t).val :=
  applyPath_subst μ A Q R a b m f t _ rfl

end Context.Locked
end RSTT.Triangulated
