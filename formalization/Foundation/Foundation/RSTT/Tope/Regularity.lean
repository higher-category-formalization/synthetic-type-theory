import Foundation.RSTT.Tope.Derivation

/-!
# Context formation throughout a tope derivation

`Deriv.form` checks the conclusion at any node. The additional requirement
for a sequent is that even the unused hypotheses there are well formed.
-/
namespace RSTT

variable {S : Signature} {T : Theory S} {n : Nat} {Ξ : CubeCtx S n}
  {Φ : TopeCtx S n} {p : Tope S n}

/-- Check the root and every premise, including each occurrence in a law. -/
def Deriv.AllContexts {Φ : TopeCtx S n} {p : Tope S n} (d : Deriv T Ξ Φ p) : Prop :=
  WF Ξ Φ ∧
    match d with
    | .hyp _ _ | .truth | .refl _ | .unit _ | .betaFst _ _ | .betaSnd _ _ | .eta _ => True
    | .absurd a _ | .left a | .right a | .inl a _ | .inr _ a | .symm a => a.AllContexts
    | .conj a b | .trans a b | .substEq _ _ a _ b => a.AllContexts ∧ b.AllContexts
    | .casesOr a b c => a.AllContexts ∧ b.AllContexts ∧ c.AllContexts
    | .rule _ _ ds => ∀ q i, (ds q i).AllContexts

/-- Only disjunction elimination introduces new assumptions. The major
premise supplies the formation judgments needed in its two branches. -/
theorem Deriv.allContexts_iff (d : Deriv T Ξ Φ p) : d.AllContexts ↔ WF Ξ Φ := by
  constructor
  · cases d <;> intro h <;> exact h.1
  · induction d with
    | hyp | truth | refl | unit | betaFst | betaSnd | eta =>
      exact fun h => ⟨h, trivial⟩
    | absurd _ _ ih | left _ ih | right _ ih | inl _ _ ih | inr _ _ ih | symm _ ih =>
      exact fun h => ⟨h, ih h⟩
    | conj _ _ ih jh | trans _ _ ih jh | substEq _ _ _ _ _ ih jh =>
      exact fun h => ⟨h, ih h, jh h⟩
    | casesOr a _ _ ih jh kh =>
      have f := a.form.disj_sides
      exact fun h => ⟨h, ih h, jh (h.cons f.1), kh (h.cons f.2)⟩
    | rule _ _ _ ih =>
      exact fun h => ⟨h, fun q i => ih q i h⟩

theorem Sequent.allContexts (d : Sequent T Ξ Φ p) : d.proof.AllContexts :=
  d.proof.allContexts_iff.mpr d.context

end RSTT
