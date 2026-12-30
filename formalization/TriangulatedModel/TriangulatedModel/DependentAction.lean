import TriangulatedModel.FreeEndpoint

/-!
# Dependent action and its computation on reflexivity

Path induction on a lifted curve yields an equality between the
transported initial value and the terminal value. Every such
extension is a weak equivalence over the full endpoint context.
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


namespace HomotopyPushout.Transport
open MonoidalClosed Identity
variable {B E D : Cubes.{u}} (p : E ⟶ B) (q : D ⟶ E)

namespace Route
variable {p q} {r : Route p q}

structure Based (r : Route p q) : Prop where
  first : reflexive p q ≫ r.first = 𝟙 _
  curve : reflexive p q ≫ r.motion = q ≫ still pathWeight E

def sectionObj (r : Route p q) := Over.mk (forget p q r)

theorem fib [Fibration q] (r : Route p q) : Fibration r.sectionObj.hom :=
  display_fibration _ _

def constantPath (h : r.Based) : D ⟶ r.sectionObj.left :=
  pullback.lift (still pathWeight D) (stationary p q) (by
    apply (criterion p q r _ _).mpr
    rw [← Category.assoc (stationary p q),stationary_frame,h.first,stationary_end,
      ← Category.assoc (stationary p q),stationary_frame,h.curve,still_natural]
    exact ⟨by rw [evalAt,still_pre,Category.id_comp],
      by rw [evalAt,still_pre,Category.id_comp],rfl⟩)

theorem constantPath_over (h : r.Based) :
    constantPath h ≫ r.sectionObj.hom = stationary p q := pullback.lift_snd _ _ _

theorem constantPath_value (h : r.Based) :
    constantPath h ≫ path p q r = still pathWeight D := pullback.lift_fst _ _ _

theorem constantPath_trivial [Fibration p] [Fibration q] (h : r.Based) :
    trivialCofibrations _ (constantPath h) := by
  have t := ((mem_trivialFibrations_iff _).mp (trivial p q r))
  have s := ((mem_trivialFibrations_iff _).mp (origin_trivial p q))
  obtain ⟨_,_⟩ := t
  obtain ⟨_,_⟩ := s
  apply section_trivial (mem_trivialFibrations (projection p q r ≫ origin p q))
  change _ ≫ (r.sectionObj.hom ≫ frame p q) ≫ origin p q = _
  rw [Category.assoc,← Category.assoc,constantPath_over,← Category.assoc,
    stationary_frame,ref_origin]

end Route

theorem along_based : (along p q).Based := by
  refine ⟨ref_origin p q,?_⟩
  change reflexive p q ≫ edge p q ≫ curve p = _
  rw [← Category.assoc,ref_edge,Category.assoc,refl_curve]

theorem fixed_based (c : Carry p q) : (fixed p q c).Based := by
  refine ⟨c.beta,?_⟩
  change reflexive p q ≫ tip p q ≫ still pathWeight E = _
  rw [← Category.assoc,ref_tip]

variable (c : Carry p q)

abbrev Lift := (along p q).sectionObj
abbrev EqAfter := (fixed p q c).sectionObj

structure Action where
  map : Lift p q ⟶ EqAfter p q c
  beta : Route.constantPath (along_based p q) ≫ map.left =
    Route.constantPath (fixed_based p q c)

def action [Fibration p] [Fibration q] : Action p q c := by
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _
    (Route.constantPath_trivial (along_based p q))
    ((fibration_iff _).mp (Route.fib (fixed p q c)))
  have sq : CommSq (Route.constantPath (fixed_based p q c))
      (Route.constantPath (along_based p q)) (EqAfter p q c).hom (Lift p q).hom :=
    ⟨(Route.constantPath_over _).trans (Route.constantPath_over _).symm⟩
  exact ⟨Over.homMk sq.lift sq.fac_right,sq.fac_left⟩

theorem action_weak [Fibration q] (a : Action p q c) : WeakEquivalence a.map.left := by
  have := ((mem_trivialFibrations_iff _).mp (Route.trivial p q (along p q))).2
  have := ((mem_trivialFibrations_iff _).mp (Route.trivial p q (fixed p q c))).2
  have w : a.map.left ≫ Route.projection p q (fixed p q c) =
      Route.projection p q (along p q) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ frame p q) (Over.w a.map))
  exact weakEquivalence_of_postcomp_of_fac w

theorem action_reindexed [Fibration q] (a : Action p q c) {W : Cubes.{u}} (x : W ⟶ Frame p q) :
    WeakEquivalence ((Universe.Split.act a.map).app (Over.mk x)).left := by
  have := Route.fib (along p q)
  have := Route.fib (fixed p q c)
  have := action_weak p q c a
  exact Fibers.total _ _

end HomotopyPushout.Transport
end RSTT.Triangulated
