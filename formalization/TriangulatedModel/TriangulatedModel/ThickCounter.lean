import TriangulatedModel.ThickInterval

/-!
# Failure of the horn estimate in the enlarged site

The element on the square used below is zero on every chain.
On a single incomparable pair of vertices its value is one.
Both endpoints of the resulting family of endomaps are zero.
-/
open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Classical

abbrev Square := next I
abbrev v : Points Square := ((0 : Fin 2),(1 : Fin 2))
abbrev w : Points Square := ((1 : Fin 2),(0 : Fin 2))

theorem incomparable : ¬(v ≤ w ∨ w ≤ v) := by
  rintro (h|h)
  · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h.2
  · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h.1

def spike : Value Square where
  base := (⊥ : Value Square).base
  pair z := if z = (v,w) then ((1 : Fin 2),(1 : Fin 2)) else ((0 : Fin 2),(0 : Fin 2))
  agrees x y c := by
    have h : (x,y) ≠ (v,w) := by
      rintro ⟨⟩
      exact incomparable c
    rw [ite_eq_right h]
    rfl

theorem visible : spike ≠ ⊥ := by
  intro h
  have e := congrArg (fun i => i.pair (v,w)) h
  change (if (v,w) = (v,w) then _ else _) = ((0 : Fin 2),(0 : Fin 2)) at e
  rw [ite_eq_left rfl] at e
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst e)

theorem invisible {X : Object} (p : X ⟶ Square)
    (h : ∀ z, p.pair z ≠ (v,w)) : reindex p spike = ⊥ := by
  apply Map.ext
  · intro; rfl
  · intro x y
    change spike.pair (p.pair (x,y)) = _
    rw [spike]
    dsimp only
    rw [ite_eq_right (h _)]
    rfl

theorem chain_zero {d : SimplexCategory} (p : chain.obj d ⟶ Square) :
    reindex p spike = ⊥ := by
  apply invisible
  rintro ⟨x,y⟩
  have c := le_total (α := Fin (d.len + 1)) x y
  rw [p.agrees x y c]
  intro e
  have h := c.imp (fun t => p.base.monotone t) (fun t => p.base.monotone t)
  rw [show p.base x = v from congrArg Prod.fst e,show p.base y = w from congrArg Prod.snd e] at h
  exact incomparable h

abbrev start {X : Object} (f : Value (next X)) := reindex (graph (⊥ : Value X)) f
abbrev finish {X : Object} (f : Value (next X)) := reindex (graph (⊤ : Value X)) f

theorem start_zero : start spike = ⊥ := by
  apply invisible
  intro z h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun t => t.1.2) h)

theorem finish_zero : finish spike = ⊥ := by
  apply invisible
  intro z h
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun t => t.2.2) h)

def DetectsEnds :=
  ∀ ⦃X : Object⦄ (f g : Value (next X)), start f = start g → finish f = finish g → f = g

def UpperEstimate :=
  ∀ ⦃X : Object⦄ (f : Value (next X)), f ≤ reindex (drop X) (finish f)

theorem not_detects : ¬DetectsEnds :=
  fun h => visible (h (X := I) spike ⊥ start_zero finish_zero)

theorem not_upper : ¬UpperEstimate := by
  intro h
  have b := h (X := I) spike
  rw [finish_zero,map_bot] at b
  exact visible (le_bot_iff.mp b)

end
end RSTT.IntervalSite
