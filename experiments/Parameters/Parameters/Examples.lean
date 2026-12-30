import Parameters.Horn
import Parameters.Displays

/-!
# A nonconstant test of the size comparison

In a three-element interval the image of the horn misses the middle
diagonal point of the triangle. Two predicates can differ there.
-/
namespace Parameters.Horn

open RSTT RSTT.Interpretation RSTT.Simplicial

def middle : Triangle (chain 1) :=
  ⟨.pair (.atom (1 : Fin 3)) (.atom (1 : Fin 3)), .pair (.atom trivial) (.atom trivial),
    show (1 : Fin 3) ≤ 1 by decide⟩

theorem missing (x : Face (chain 1)) : inclusion (chain_models 1) x ≠ middle := by
  intro e
  have h : (chain 1).Contains horn₂₁ (inclusion (chain_models 1) x).val := x.property
  rw [e] at h
  have q := h.2
  change Val.atom (1 : Fin 3) = .atom 2 ∨ Val.atom (1 : Fin 3) = .atom 0 at q
  rcases q with q | q <;> cases q

def predicates : Open.{0,0} := ⟨Triangle (chain 1), fun _ => Prop⟩

theorem manyFillers : ¬ IsEquiv (restrict (inclusion (chain_models 1)) predicates.family) := by
  let j := inclusion (chain_models 1)
  let f : Fiber (restrict j predicates.family) (fun _ => False) := ⟨fun _ => False, rfl⟩
  let g : Fiber (restrict j predicates.family) (fun _ => False) :=
    ⟨fun y => y = middle, funext fun x => propext (iff_false_intro (missing x))⟩
  intro h
  obtain ⟨c, hc⟩ := h (fun _ => False)
  have same := (hc g).symm.trans (hc f)
  have e : (middle = middle) = False := congrFun (congrArg Subtype.val same) middle
  exact Eq.mp e rfl

theorem manyFillersLifted :
    ¬ IsEquiv (restrict (raised.{0,0,1,2} (inclusion (chain_models 1)))
      (larger.{0,0,2,3} predicates.family)) :=
  fun h => manyFillers ((invariant (chain_models 1) predicates.family).mpr h)

/-- A chosen classification into any code system preserves this failure. -/
theorem manyFillersCoded {U : Tarski} (q : Classification predicates U) :
    ¬ IsEquiv (restrict (inclusion (chain_models 1)) (U.family ∘ q.name)) :=
  fun h => manyFillers ((q.restriction _).mpr h)

end Parameters.Horn
