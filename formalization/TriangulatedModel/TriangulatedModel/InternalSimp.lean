import TriangulatedModel.ComparisonParameters
import TriangulatedModel.SmallEquivalence

/-!
# The dependent type of simpliciality

Take the dependent product over the interval square of the internal
equivalence predicate of the constant function map on each comparison
proposition. Its points detect precisely the fibrant types for which
the derived reflection unit is an equivalence. Its entire space of
witnesses is then contractible.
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


open MonoidalCategory CartesianMonoidalCategory

namespace Simplicial.Test

open Universe.Split

theorem product {B X : Cubes.{u}} :
    IsPullback (snd B X) (fst B X) (terminal.from X) (terminal.from B) := by
  refine IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_
  · intro T f g e w
    exact CartesianMonoidalCategory.hom_ext f g w e
  · exact fun _ a b _ => ⟨lift b a,lift_snd _ _,lift_fst _ _⟩

variable (X : Cubes.{u}) [IsFibrant X]

theorem product_fibration (B : Cubes.{u}) : Fibration (trivialFamily B X).hom :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback product (mem_fibrations _))

local instance : Fibration regionMap.{u} := region_fib

theorem sections_fibration : Fibration (sections regionMap X).hom := by
  have : Fibration (fst regionType.{u} X) := product_fibration X _
  exact Products.fibration _ _

abbrev comparison (X : Cubes.{u}) := test regionMap X
abbrev predicate (X : Cubes.{u}) := Fibers.proof (comparison X)
abbrev type (X : Cubes.{u}) := Products.object (terminal.from squareBase) (predicate X)
abbrev proof (X : Cubes.{u}) := Products.display (terminal.from squareBase) (predicate X)

theorem predicate_fibration : Fibration (predicate X) := by
  have := product_fibration X squareBase
  have := sections_fibration X
  exact Fibers.proof_fibration _

theorem type_fibrant : IsFibrant (type X) := by
  have := predicate_fibration X
  have := square_fibrant.{u}
  exact (isFibrant_iff_of_isTerminal (proof X) terminalIsTerminal).mpr
    (Products.fibration _ _)

theorem detection :
    Nonempty (⊤_ _ ⟶ type X) ↔ WeakEquivalence (comparison X).left := by
  have := product_fibration X squareBase
  have := sections_fibration X
  let u := 𝟙 (⊤_ Cubes.{u})
  let p := terminal.from squareBase.{u}
  let z := pullback.snd u p
  have iz : IsIso z := (IsPullback.of_hasPullback u p).isIso_snd_of_isIso
  have e (a : Over squareBase.{u}) : IsIso (second (Over.mk z) a) :=
    (IsPullback.of_hasPullback z a.hom).isIso_snd_of_isIso
  constructor
  · rintro ⟨g⟩
    have w : g ≫ proof X = u := terminalIsTerminal.hom_ext _ _
    have c := (Fibers.detects (comparison X) z).mp
      ⟨_,Products.evaluate_over p (predicate X) u g w⟩
    have := e (trivialFamily squareBase X)
    have := e (sections regionMap X)
    exact weakEquivalence_of_precomp_of_fac (act_second (comparison X) (Over.mk z)).symm
  · intro h
    obtain ⟨a,w⟩ := (Fibers.detects (comparison X) z).mpr (Fibers.total z _)
    exact ⟨Products.abstraction p (predicate X) u a w⟩

theorem internal : Nonempty (⊤_ _ ⟶ type X) ↔ IsSimp X := by
  rw [detection]
  have := fibration X (p := regionMap)
  exact ⟨fun w => to_simp ((mem_trivialFibrations_iff _).mpr ⟨this,w⟩),
    fun h => (mem_trivialFibrations_iff _).mp (trivial X h) |>.2⟩

theorem contractible (h : IsSimp X) : trivialFibrations _ (proof X) := by
  have := product_fibration X squareBase
  have := sections_fibration X
  have : WeakEquivalence (comparison X).left :=
    (mem_trivialFibrations_iff _).mp (trivial X h) |>.2
  have t : trivialFibrations _ (predicate X) := by
    rw [← cofibrations_rlp]
    intro A B i hi
    have := (cof_iff _).mp ((cofibration_iff _).mpr hi)
    constructor
    intro a b sq
    exact Fibers.relative (comparison X) sq (Fibers.total _ _)
  rw [← cofibrations_rlp]
  intro A B i hi
  have := (cof_iff _).mp ((cofibration_iff _).mpr hi)
  constructor
  intro a b sq
  exact Products.relift _ _ sq ((trivialFibrations _).of_isPullback
    (IsPullback.of_hasPullback _ _).flip t)

theorem reflection_iff (R : Resolution X) :
    Nonempty (⊤_ _ ⟶ type X) ↔ Flat.Invertible R.unit :=
  (internal X).trans (Flat.internal_criterion R)

section Size

open Universe

theorem interval_small : CellSmall interval.{u+1} := by
  intro j d
  change Small.{u} (ULift.{u+1} (j.unop ⟶ Shape.interval))
  infer_instance

theorem region_small : IsSmall regionMap.{u+1} := by
  intro I y
  have : Subsingleton (Fiber (raw.map regionMap) y) := by
    constructor
    intro a b
    exact Subtype.ext (Subtype.ext (a.property.trans b.property.symm))
  infer_instance

theorem small {X : Cubes.{u+1}} (h : IsSmall (terminal.from X)) : IsSmall (proof X) := by
  have l : IsSmall (trivialFamily squareBase X).hom := small_pullback product h
  have r : IsSmall (sections regionMap X).hom :=
    small_pi region_small (small_pullback product h)
  exact small_pi (small_of_cells _ (small_tensor interval_small interval_small))
    (small_isEquiv l r (comparison X))

theorem coded {X : Cubes.{u+1}} [IsFibrant X] (h : IsSmall (terminal.from X)) :
    HasCode (proof X) := by
  have := predicate_fibration X
  have := square_fibrant.{u+1}
  exact (recognized _).mpr ⟨small h, Products.fibration _ _⟩

end Size
end Simplicial.Test
end RSTT.Triangulated
