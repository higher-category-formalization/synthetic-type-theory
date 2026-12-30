import TriangulatedModel.FamilyCriterion

/-!
# The relative dependent type of simpliciality

For any display over B, form the object of witnesses over B of
Π i j, isEquiv (λ x _ → x) on the comparability region. A section
exists precisely for a local family. In this case the whole display
is a trivial fibration, and smallness is preserved.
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
namespace Simplicial.Family
variable {B X U V : Cubes.{u}} (p : X ⟶ B)

abbrev predicate := Fibers.proof (comparison p)
abbrev type := Products.object (base B) (predicate p)
abbrev proof := Products.display (base B) (predicate p)

variable [Fibration p]

theorem base_fib : Fibration (base B) := by
  have := square_fibrant.{u}
  exact Test.product_fibration _ _

theorem sections_fib : Fibration (sections p).hom := by
  have := source_fib p
  have := region_fib (B := B)
  have : Fibration (pullback.snd (source p).hom (regionOf B).hom) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  exact Products.fibration (regionOf B).hom (pullback.snd (source p).hom (regionOf B).hom)

theorem predicate_fib : Fibration (predicate p) := by
  have := source_fib p
  have := sections_fib p
  exact Fibers.proof_fibration _

theorem fibration : Fibration (proof p) := by
  have := base_fib (B := B)
  have := predicate_fib p
  exact Products.fibration _ _

open Universe.Split in
theorem detection :
    (∃ a : B ⟶ type p, a ≫ proof p = 𝟙 B) ↔ WeakEquivalence (comparison p).left := by
  have := source_fib p
  have := sections_fib p
  let u := 𝟙 B
  let z := pullback.snd u (base B)
  have iz : IsIso z := (IsPullback.of_hasPullback u (base B)).isIso_snd_of_isIso
  have e (a : Over (parametersOf B)) : IsIso (second (Over.mk z) a) :=
    (IsPullback.of_hasPullback z a.hom).isIso_snd_of_isIso
  constructor
  · rintro ⟨g,w⟩
    have c := (Fibers.detects (comparison p) z).mp
      ⟨_,Products.evaluate_over (base B) (predicate p) u g w⟩
    have := e (source p)
    have := e (sections p)
    exact weakEquivalence_of_precomp_of_fac (act_second (comparison p) (Over.mk z)).symm
  · intro h
    obtain ⟨a,w⟩ := (Fibers.detects (comparison p) z).mpr (Fibers.total z _)
    exact ⟨_,Products.abstraction_over (base B) (predicate p) u a w⟩

theorem internal : (∃ a : B ⟶ type p, a ≫ proof p = 𝟙 B) ↔ Reflect.Local p :=
  (detection p).trans (criterion p)

theorem contractible (h : Reflect.Local p) : trivialFibrations _ (proof p) := by
  have := source_fib p
  have := sections_fib p
  have := (criterion p).mpr h
  have t : trivialFibrations _ (predicate p) := by
    rw [← cofibrations_rlp]
    intro A B i hi
    have := (cof_iff _).mp ((cofibration_iff _).mpr hi)
    constructor
    intro a b sq
    exact Fibers.relative (comparison p) sq (Fibers.total _ _)
  rw [← cofibrations_rlp]
  intro A B i hi
  have := (cof_iff _).mp ((cofibration_iff _).mpr hi)
  constructor
  intro a b sq
  exact Products.relift _ _ sq ((trivialFibrations _).of_isPullback
    (IsPullback.of_hasPullback _ _).flip t)

open Universe

theorem small {B X : Cubes.{u+1}} {p : X ⟶ B} (h : IsSmall p) : IsSmall (proof p) := by
  have a : IsSmall (source p).hom :=
    small_pullback (IsPullback.of_hasPullback _ p).flip h
  have b : IsSmall (regionOf B).hom :=
    small_pullback (IsPullback.of_hasPullback _ regionMap).flip Test.region_small
  have d : IsSmall (sections p).hom :=
    small_pi b (small_pullback (IsPullback.of_hasPullback _ _) a)
  have e : IsSmall (base B) := small_pullback Test.product
    (small_of_cells _ (small_tensor Test.interval_small Test.interval_small))
  exact small_pi e (small_isEquiv a d (comparison p))

theorem coded {B X : Cubes.{u+1}} {p : X ⟶ B} [Fibration p] (h : IsSmall p) :
    HasCode (proof p) :=
  (recognized _).mpr ⟨small h,fibration p⟩

end Simplicial.Family
end RSTT.Triangulated
