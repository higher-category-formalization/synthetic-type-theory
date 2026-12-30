import TriangulatedModel.ThickLocalized

/-! Local unary bounds, polynomial identity and vertex inequalities.
The tests allow arbitrary base change and apply to every target
satisfying the comparison test on internal homs. -/

open CategoryTheory Opposite TinyInterval.Derived MonoidalClosed
open HomotopicalAlgebra HigherToposTheory
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
attribute [local instance] kanQuillenModelCategory

variable {P Q : Object} {X Z : Spaces.{u}}

theorem restrict_mono (i : Q ⟶ P) : Monotone (reindex i) := by
  intro a b v
  exact inf_eq_left.mp ((map_inf (reindex i) a b).symm.trans
    (congrArg (reindex i) (inf_eq_left.mpr v)))

def equation (f g : Value P) : Test P where
  holds p := reindex p f = reindex p g
  pull i _ h := congrArg (reindex i) h

def inequality (f g : Value P) : Test P where
  holds p := reindex p f ≤ reindex p g
  pull i _ h := restrict_mono i h

def estimate (f : Value (next P)) : Test (next P) where
  holds p := Bounds f p
  pull i _ h := ⟨restrict_mono i h.1,restrict_mono i h.2⟩

theorem equation_covered {f g : Value P} (h : f.base = g.base) :
    (equation f g).Covered := fun _ p s => sorted_eq p s f g h

theorem inequality_covered {f g : Value P} (h : f.base ≤ g.base) :
    (inequality f g).Covered := fun _ p s => sorted_le p s f g h

theorem estimate_covered (f : Value (next P)) :
    (estimate f).Covered := fun _ p s => sorted_bounds p s f

theorem local_inequality {f g : Value P} (h : f.base ≤ g.base) (x : X ⟶ represented P)
    (l : ComparisonLocal Z) :
    WeakEquivalence ((pre ((inequality f g).inclusion x)).app Z) :=
  Test.weak _ x (inequality_covered h) l

theorem local_polynomial (f : Value (next P)) (x : X ⟶ represented (next P))
    (l : ComparisonLocal Z) :
    WeakEquivalence ((pre ((equation f (polynomial f)).inclusion x)).app Z) :=
  Test.weak _ x (equation_covered (normal_base f)) l

theorem local_unary (f : Value (next P)) (x : X ⟶ represented (next P))
    (l : ComparisonLocal Z) :
    WeakEquivalence ((pre ((estimate f).inclusion x)).app Z) :=
  Test.weak _ x (estimate_covered f) l

theorem strict_unary (f : Value (next P)) (x : X ⟶ represented (next P))
    (l : Local Z) : Function.Bijective (fun g : X ⟶ Z => (estimate f).inclusion x ≫ g) :=
  Test.dense _ x (estimate_covered f) l

theorem strict_failure : ¬(estimate spike).holds (𝟙 Square) := by
  intro h
  have k : spike ≤ reindex (drop I) (finish spike) := h.2
  rw [finish_zero,map_bot] at k
  exact visible (le_bot_iff.mp k)

end
end RSTT.IntervalSite
