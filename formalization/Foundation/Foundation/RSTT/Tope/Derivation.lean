import Foundation.RSTT.Tope.Substitution

/-!
# Primitive tope rules

Figure 2 of Riehl–Shulman, v5. The local judgment checks the hypotheses
it uses. A complete sequent also checks the formation of the full context.
All structural transformations, including cut, are defined separately.
-/
namespace RSTT

variable {S : Signature} {n : Nat}

/-- Local derivation trees. In `substEq`, the fresh point has index 0.
The two explicit typings fix the cube suppressed in the equality tope.
The premises of an additional law are proved, not silently assumed. -/
inductive Deriv (T : Theory S) (Ξ : CubeCtx S n) : TopeCtx S n → Tope S n → Type where
  | hyp : Slot Φ p → Form Ξ p → Deriv T Ξ Φ p
  | truth : Deriv T Ξ Φ .top
  | absurd : Deriv T Ξ Φ .bot → Form Ξ p → Deriv T Ξ Φ p
  | conj : Deriv T Ξ Φ p → Deriv T Ξ Φ q → Deriv T Ξ Φ (.conj p q)
  | left : Deriv T Ξ Φ (.conj p q) → Deriv T Ξ Φ p
  | right : Deriv T Ξ Φ (.conj p q) → Deriv T Ξ Φ q
  | inl : Deriv T Ξ Φ p → Form Ξ q → Deriv T Ξ Φ (.disj p q)
  | inr : Form Ξ p → Deriv T Ξ Φ q → Deriv T Ξ Φ (.disj p q)
  | casesOr : Deriv T Ξ Φ (.disj p q) →
      Deriv T Ξ (p :: Φ) r → Deriv T Ξ (q :: Φ) r → Deriv T Ξ Φ r
  | refl : Typed Ξ s I → Deriv T Ξ Φ (.eq s s)
  | symm : Deriv T Ξ Φ (.eq s t) → Deriv T Ξ Φ (.eq t s)
  | trans : Deriv T Ξ Φ (.eq s t) → Deriv T Ξ Φ (.eq t u) → Deriv T Ξ Φ (.eq s u)
  | substEq {p : Tope S (n+1)} :
      Typed Ξ s I → Typed Ξ t I → Deriv T Ξ Φ (.eq s t) →
      Form (Ξ.push I) p → Deriv T Ξ Φ (p.inst s) → Deriv T Ξ Φ (p.inst t)
  | unit : Typed Ξ t .unit → Deriv T Ξ Φ (.eq t .unit)
  | betaFst : Typed Ξ s I → Typed Ξ t J → Deriv T Ξ Φ (.eq (.fst (.pair s t)) s)
  | betaSnd : Typed Ξ s I → Typed Ξ t J → Deriv T Ξ Φ (.eq (.snd (.pair s t)) t)
  | eta : Typed Ξ t (.prod I J) → Deriv T Ξ Φ (.eq t (.pair (.fst t) (.snd t)))
  | rule (r : T.Rule) {σ : PSub S (T.law r).arity n} :
      TypedSub (T.law r).ctx Ξ σ →
      (∀ p, Slot (T.law r).premises p → Deriv T Ξ Φ (p.subst σ)) →
      Deriv T Ξ Φ ((T.law r).conclusion.subst σ)

/-- A well-formed sequent together with its proof tree. -/
structure Sequent (T : Theory S) (Ξ : CubeCtx S n) (Φ : TopeCtx S n) (p : Tope S n) where
  context : WF Ξ Φ
  proof : Deriv T Ξ Φ p

/-- The propositional judgment forgets the choice of proof tree. -/
def Entails (T : Theory S) (Ξ : CubeCtx S n) (Φ : TopeCtx S n) (p : Tope S n) : Prop :=
  Nonempty (Sequent T Ξ Φ p)

variable {T : Theory S} {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {p : Tope S n}

theorem Form.eq_sides {s t : Point S n} (h : Form Ξ (.eq s t)) :
    ∃ I, Typed Ξ s I ∧ Typed Ξ t I := by
  cases h with
  | eq a b => exact ⟨_, a, b⟩

/-- Local regularity, including the sort match in transitivity. -/
theorem Deriv.form (d : Deriv T Ξ Φ p) : Form Ξ p := by
  induction d with
  | hyp _ hp | absurd _ hp _ => exact hp
  | truth => exact .top
  | conj _ _ h k => exact .conj h k
  | left _ h => cases h; assumption
  | right _ h => cases h; assumption
  | inl _ k h | inr h _ k => exact .disj h k
  | casesOr _ _ _ _ h _ => exact h
  | refl a => exact .eq a a
  | symm _ h => obtain ⟨_, a, b⟩ := h.eq_sides; exact .eq b a
  | trans _ _ h k =>
    obtain ⟨_, a, b⟩ := h.eq_sides
    obtain ⟨_, b', c⟩ := k.eq_sides
    cases b.unique b'
    exact .eq a c
  | substEq _ t _ h _ _ _ => exact h.inst t
  | unit t => exact .eq t .unit
  | betaFst s t => exact .eq (.fst (.pair s t)) s
  | betaSnd s t => exact .eq (.snd (.pair s t)) t
  | eta t => exact .eq t (.pair (.fst t) (.snd t))
  | rule r h _ _ => exact (T.law r).output.subst h

theorem Entails.regular (d : Entails T Ξ Φ p) : WF Ξ Φ ∧ Form Ξ p := by
  obtain ⟨d⟩ := d
  exact ⟨d.context, d.proof.form⟩

theorem Form.disj_sides {q : Tope S n} (h : Form Ξ (.disj p q)) :
    Form Ξ p ∧ Form Ξ q := by
  cases h with
  | disj a b => exact ⟨a, b⟩

/-- Disjunction commutes by the two introductions and case analysis. -/
def Deriv.orSwap {q : Tope S n} (d : Deriv T Ξ Φ (.disj p q)) :
    Deriv T Ξ Φ (.disj q p) :=
  let h := d.form.disj_sides
  .casesOr d (.inr h.2 (.hyp .here h.1)) (.inl (.hyp .here h.2) h.1)

end RSTT
