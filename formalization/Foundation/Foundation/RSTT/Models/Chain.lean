import Foundation.RSTT.Models.Valuation
import Foundation.RSTT.Simplicial.Interval

/-!
# Finite chains for the simplicial theory

The strict interval laws allow interior values. A three-element chain
refutes the proposed cover by its endpoints, using only the semantics
of points and topes.
-/

namespace RSTT.Simplicial

open Interpretation

/-- The interval has `n + 2` elements, with endpoints at the extremes. -/
def chain (n : Nat) : Interpretation.{0} sig where
  Carrier := Fin (n + 2)
  sort _ _ := True
  const
    | .zero => 0
    | .one => Fin.last (n + 1)
  sorted _ := trivial
  rel _ x y := x ≤ y

private theorem intervalEnv {n m : Nat} {ρ : (chain n).Env m}
    (a : (chain n).Assigns (intervalCtx m) ρ) :
    ∃ f : Fin m → Fin (n + 2), ρ = fun i => .atom (f i) := by
  refine ⟨fun i => match ρ i with | .atom x => x | _ => 0, ?_⟩
  funext i
  obtain ⟨x, e, _⟩ := (a i).atom_exists
  simp only [e]

theorem chain_models (n : Nat) : (chain n).Models theory := by
  intro r
  cases r <;> simp only [theory, Rule.law] <;>
    intro ρ a hs <;> obtain ⟨f, rfl⟩ := intervalEnv a
  case refl => exact Fin.le_refl _
  case trans =>
    have xy : f 0 ≤ f 1 := hs _ (.head _)
    have yz : f 1 ≤ f 2 := hs _ (.tail _ (.head _))
    exact Fin.le_trans xy yz
  case antisymm =>
    have xy : f 0 ≤ f 1 := hs _ (.head _)
    have yx : f 1 ≤ f 0 := hs _ (.tail _ (.head _))
    exact congrArg Val.atom (Fin.le_antisymm xy yx)
  case total => exact Fin.le_total (f 0) (f 1)
  case lower => exact Fin.zero_le (f 0)
  case upper => exact Fin.le_last (f 0)
  case distinct =>
    have eq : Val.atom (0 : Fin (n + 2)) = .atom (Fin.last (n + 1)) := hs _ (.head _)
    exact Nat.noConfusion (congrArg Fin.val (Val.atom.inj eq))

/-- There is no proof of absurdity in the empty context. -/
theorem not_bot : ¬ Entails theory CubeCtx.empty [] .bot := by
  intro d
  exact (chain_models 0).entails (ρ := Fin.elim0) d
    (fun i => Fin.elim0 i) (by simp [Satisfies])

/-- The middle element of the three-element chain belongs to neither end. -/
theorem not_endpoint_cover :
    ¬ Entails theory (intervalCtx 1) [] (.disj (.eq (.var 0) zero) (.eq (.var 0) one)) := by
  intro d
  have h := (chain_models 1).entails (ρ := fun _ => .atom (1 : Fin 3)) d
    (fun _ => .atom trivial) (by simp [Satisfies])
  change Val.atom (1 : Fin 3) = .atom 0 ∨ Val.atom (1 : Fin 3) = .atom 2 at h
  rcases h with h | h <;> cases h

end RSTT.Simplicial
