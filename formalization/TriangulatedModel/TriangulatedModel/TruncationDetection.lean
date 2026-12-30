import TriangulatedModel.TruncationRestriction

/-!
# The truncation unit detects propositions

Over an arbitrary parameter, invertibility of the unit is
equivalent to existence of the internal proof of propositionality.
Whenever the latter exists its display is a trivial fibration.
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


namespace Truncation
open Universe


open HomotopyPushout Universe.Split

variable {E B V : Cubes.{u}} (p : E ⟶ B) (x : V ⟶ B)

def unit : Over.mk p ⟶ Over.mk (inclusion p) := Over.homMk (inc p) (inc_inclusion p)
abbrev reindex := sub (Over.mk x) (unit p)
abbrev region := pullback.fst x (inclusion p)

theorem support_square : IsPullback (𝟙 E) (inc p) p (inclusion p) :=
  IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans (inc_inclusion p).symm⟩

theorem indexed_square :
    IsPullback (pullback.snd x p) (reindex p x) p (region p x ≫ x) := by
  have w := (act_square (unit p) (Over.mk x)).paste_horiz (support_square p)
  change IsPullback (pullback.snd x p ≫ 𝟙 _) (reindex p x) p
    (pullback.snd x (inclusion p) ≫ inclusion p) at w
  rw [Category.comp_id,← pullback.condition] at w
  exact w

instance : Epi (reindex p x) := by
  have : Epi (unit p).left := inferInstanceAs (Epi (inc p))
  exact epi_of_pullback (act_square (unit p) (Over.mk x))

instance [Fibration p] : Fibration (reindex p x) :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback (indexed_square p x) (mem_fibrations _))

variable [Fibration p]

theorem from_mere (d : V ⟶ (mere p).left) (e : d ≫ (mere p).hom = x) :
    trivialFibrations _ (reindex p x) :=
  Truncation.trivial p (indexed_square p x) (region p x ≫ d)
    ((Category.assoc _ _ _).trans (congrArg (region p x ≫ ·) e))
    (reindex p x) (pullback.snd x p) (indexed_square p x).w

theorem mere_trivial [WeakEquivalence (reindex p x)] :
    trivialFibrations _ (pullback.fst x (mere p).hom) := by
  apply Products.pulled_trivial
  apply Products.pulled_trivial
  apply Contracts.extend_endpoint p (pullback.snd x p) ((indexed_square p x).w)
  exact (trivialFibrations _).of_isPullback
    (IsPullback.of_right' (IsPullback.of_hasPullback _ _).flip (indexed_square p x))
      (mem_trivialFibrations _)

theorem detects :
    (∃ d : V ⟶ (mere p).left, d ≫ (mere p).hom = x) ↔ WeakEquivalence (reindex p x) := by
  constructor
  · rintro ⟨d,e⟩
    exact (mem_trivialFibrations_iff _).mp (from_mere p x d e) |>.2
  intro h
  have : Cofibration (initial.to V) := (cof_iff _).mpr inferInstance
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (mere_trivial p x)
  have t : CommSq (initial.to _) (initial.to V) (pullback.fst x (mere p).hom) (𝟙 V) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨t.lift ≫ pullback.snd x (mere p).hom,by
    rw [Category.assoc,← pullback.condition,← Category.assoc,t.fac_right,Category.id_comp]⟩

end Truncation
end RSTT.Triangulated
