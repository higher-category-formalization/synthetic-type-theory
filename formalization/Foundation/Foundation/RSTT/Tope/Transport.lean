import Foundation.RSTT.Tope.Structural
import Foundation.RSTT.Tope.Congruence

/-!
# Transport along pointwise equal substitutions

The ambient hypotheses stay fixed. For each entry of the tuple, the
motive for Figure 2 is the given tope with that entry left as a fresh
variable. Regularity of the equalities supplies the typings of τ.
-/
namespace RSTT.Deriv

variable {S : Signature} {T : Theory S} {m n : Nat}
  {Υ : CubeCtx S m} {Ξ : CubeCtx S n} {Φ : TopeCtx S n}
  {σ τ : PSub S m n} {p : Tope S m}

/-- Transport a derivation of `p[σ]` to one of `p[τ]` under the same hypotheses. -/
def transport (hp : Form Υ p) (hσ : TypedSub Υ Ξ σ)
    (eqs : ∀ i, Deriv T Ξ Φ (.eq (σ i) (τ i))) (d : Deriv T Ξ Φ (p.subst σ)) :
    Deriv T Ξ Φ (p.subst τ) := by
  refine substSteps (fun θ => p.subst θ) hσ eqs d ?_
  intro j ρ hρ
  have step := substEq (hσ j) ((eqs j).rightTyped (hσ j)) (eqs j) (hp.subst hρ)
  simp only [Tope.inst, Tope.subst_comp] at step
  exact step

/-- The corresponding entailment with `p[σ]` as the newest hypothesis. -/
def transportHyp (hp : Form Υ p) (hσ : TypedSub Υ Ξ σ)
    (eqs : ∀ i, Deriv T Ξ Φ (.eq (σ i) (τ i))) :
    Deriv T Ξ (p.subst σ :: Φ) (p.subst τ) :=
  transport hp hσ (fun i => (eqs i).weaken (p.subst σ)) (.hyp .here (hp.subst hσ))

end RSTT.Deriv
