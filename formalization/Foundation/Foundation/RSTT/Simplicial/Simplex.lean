import Foundation.RSTT.Shape.Basic
import Foundation.RSTT.Simplicial.Rules

/-!
# Simplices

RS v5, §3.2, pp. 14–15. The dimension is an external Lean natural number.
The product is left associated, so the final coordinate is the right
projection and the preceding tuple is the left projection.
-/
namespace RSTT.Simplicial

def power : Nat → Cube sig
  | 0 => .unit
  | 1 => interval
  | d+2 => .prod (power (d+1)) interval

variable {n : Nat} {Ξ : CubeCtx sig n}

/-- The chain t_d ≤ ... ≤ t₁. The first inequality is at the root.
For dimensions zero and one there are no inequalities. -/
def ordered : Nat → Point sig n → Tope sig n
  | 0, _ => .top
  | 1, _ => .top
  | 2, t => le t.snd t.fst
  | d+3, t => .conj (le t.snd t.fst.snd) (ordered (d+2) t.fst)

theorem ordered_form (d : Nat) {t : Point sig n} (ht : Typed Ξ t (power d)) :
    Form Ξ (ordered d t) := by
  match d with
  | 0 | 1 => exact .top
  | 2 => exact leForm (.snd ht) (.fst ht)
  | d+3 => exact .conj (leForm (.snd ht) (.snd (.fst ht))) (ordered_form (d+2) (.fst ht))

theorem ordered_subst {m : Nat} (d : Nat) (t : Point sig n) (σ : PSub sig n m) :
    (ordered d t).subst σ = ordered d (t.subst σ) := by
  match d with
  | 0 | 1 | 2 => rfl
  | d+3 => exact congrArg (Tope.conj _) (ordered_subst (d+2) t.fst σ)

def simplex (d : Nat) : Shape (power d) where
  pred := ordered d (.var 0)
  form := ordered_form d (.var 0)

@[simp] theorem simplex_atPoint (d : Nat) (t : Point sig n) :
    (simplex d).atPoint t = ordered d t :=
  ordered_subst d (.var 0) (fun _ => t)

end RSTT.Simplicial
