import Foundation.RSTT.Absolute.Derived.Extension.ProductFamily
import Foundation.RSTT.Models.Chain
import Foundation.RSTT.Simplicial.Rules

/-! Separating premises is weaker than separating ordinary derivability. -/
namespace RSTT.Absolute
open Simplicial Interpretation

abbrev x : Point sig 2 := .var 0
abbrev y : Point sig 2 := .var 1
abbrev overlap : Base theory 2 :=
  ⟨intervalCtx 2, [.conj (le y x) (le x y)]⟩

def localPair : Holds overlap (.eq (.pair x y) (.pair x x)) := by
  have a : Typed (intervalCtx 2) x interval := .var 0
  have b : Typed (intervalCtx 2) y interval := .var 1
  let f := Form.conj (leForm b a) (leForm a b)
  let h : Deriv theory _ [Tope.conj (le y x) (le x y)] _ := .hyp .here f
  exact ⟨.cons .nil f, .pairCongr a b (.refl a) (leAntisymm h.left h.right)⟩

/-- Forgetting the two inequalities admits x=1 and y=0.
Consequently the B constructor cannot take this pair of arguments. -/
theorem noGlobalPair : ¬ Nonempty (Global overlap (.pair x y) (.pair x x)) := by
  rintro ⟨d⟩
  let ρ : (chain 0).Env 2 := fun i => .atom (if i = 0 then (1 : Fin 2) else (0 : Fin 2))
  have h := (chain_models 0).sound (ρ := ρ)
    d.absolute (fun _ => .atom trivial) (by simp [Satisfies])
  change Val.pair (.atom (1 : Fin 2)) (.atom 0) = .pair (.atom 1) (.atom 1) at h
  cases h

end RSTT.Absolute
