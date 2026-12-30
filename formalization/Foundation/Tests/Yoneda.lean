import Foundation.RSTT.Covariant
import Foundation.RSTT.Yoneda

/-! Open uses across RS §§7–9. No closed base type or universe of families is assumed. -/
namespace Tests.Yoneda
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal
open RSTT.Simplicial.Segal.Yoneda

variable {n m l : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {σ : TSub sig n m l} {A : Ty sig n m} {P Q : Ty sig n (m+1)}
  {a x y f g u : Tm sig n m}

-- The base of the outer family is arbitrary. Its fiber supplies the inner Segal type.
example (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (d : Covariant B Γ (fiberAt P a) Q) (v : HasType B Γ u (fiberAt P a))
    (ax : Relative.Funext B Γ hi line) (w : WeakFunext B Γ) :
    Witness B Γ ((maps (fiberAt P a) u Q).isEquiv (fiberAt Q u) (evid u)) :=
  evaluationEquiv d (discreteSegal (c.fiberDiscrete t) ax) v w

-- Substitution in the actual action, including its covariance witness.
example (c : Covariant B Γ A P) (r : Edge B Γ A x y f)
    (v : HasType B Γ u (fiberAt P x)) (s : TypedSubst B Γ Δ σ) :
    HasType B Δ ((action c.proof.term f u).sub σ) ((fiberAt P y).sub σ) := by
  rw [action_sub, fiberAt, Ty.inst_sub]
  have h : HasType B Δ (u.sub σ) ((fiberAt P x).sub σ) := v.replace s
  rw [fiberAt, Ty.inst_sub] at h
  exact (c.sub s).act (r.sub s) h

-- Reconstruct the inverse after changing the ambient ordinary telescope.
example (c : Covariant B Γ A P) (t : HasType B Γ a A) (S : Witness B Γ (isSegal A))
    (s : TypedSubst B Γ Δ σ) (w : WeakFunext B Δ) :
    Witness B Δ (((fiberAt P a).isEquiv (maps A a P) (yon c.proof.term)).sub σ) := by
  rw [Ty.isEquiv_sub, fiberAt, Ty.inst_sub, maps_sub, yon_sub]
  have h : HasType B Δ (S.term.sub σ) ((isSegal A).sub σ) := S.typed.replace s
  rw [isSegal_sub] at h
  exact yonEquiv (c.sub s) h.witness (t.replace s) w

-- A representation gives an initial element. Evaluate any further covariant
-- family on the total type there, without a new Segal assumption for the total.
example (c : Covariant B Γ A P) (t : HasType B Γ a A) (S : Witness B Γ (isSegal A))
    (j : HasType B Γ g (maps A a P)) (e : Witness B Γ (pointwise A a P g))
    (d : Covariant B Γ (.sigma A P) Q) (w : WeakFunext B Γ) :
    let z := Tm.pair a (atId a g)
    Witness B Γ ((Ty.pi (.sigma A P) Q).isEquiv (fiberAt Q z) (InitialObject.eval z)) :=
  InitialObject.theorem97 d (Derivation.pair t.regular.out c.family t (value t j))
    (represented c S t j e w) w

-- The connection gives both equivalences without a base Segal assumption.
example (c : Covariant B Γ A P) (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Witness B Γ ((maps A a P).isEquiv (fiberAt P a) (evid a)) :=
  (Direct.inverse c t w).equiv

example (c : Covariant B Γ (coslice A a) P) (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Witness B Γ ((A.curried (outgoing A a) P).isEquiv (fiberAt P (root a)) (dependentEval a)) :=
  (Direct.dependentInverse c t w).equiv

-- The computation on a given arrow needs no extensionality.
example (c : Covariant B Γ (coslice A a) P) (r : Edge B Γ A a x f)
    (v : HasType B Γ u (fiberAt P (root a))) :
    TmEq B Γ ((((Tm.compose .curryMap (Direct.extend c.proof.term)).app u).app x).app f)
      (action c.proof.term (Connection.lift f) u) (fiberAt P (.pair x f)) :=
  Direct.atArrow c r.src v r

end Tests.Yoneda
