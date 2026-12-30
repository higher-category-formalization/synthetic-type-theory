import Foundation.RSTT.Tope.Derivation

/-!
# Point substitution in derivations

The motive in the equality rule is the only place in Figure 2 where
a substitution must cross a fresh point variable. An application of a
theory rule carries its own substitution, which composes with the new one.
-/
namespace RSTT

variable {S : Signature} {T : Theory S} {n m : Nat}
  {Ξ : CubeCtx S n} {Υ : CubeCtx S m} {σ : PSub S n m} {r : Ren n m}

namespace Deriv

/-- Substitute points simultaneously, rebuilding a proof with the same rules. -/
def subst {Φ : TopeCtx S n} {p : Tope S n}
    (d : Deriv T Ξ Φ p) (h : TypedSub Ξ Υ σ) :
    Deriv T Υ (TopeCtx.subst σ Φ) (p.subst σ) :=
  match d with
  | .hyp i hp => .hyp (i.map (Tope.subst σ)) (hp.subst h)
  | .truth => .truth
  | .absurd a hp => .absurd (a.subst h) (hp.subst h)
  | .conj a b => .conj (a.subst h) (b.subst h)
  | .left a => .left (a.subst h)
  | .right a => .right (a.subst h)
  | .inl a hq => .inl (a.subst h) (hq.subst h)
  | .inr hp b => .inr (hp.subst h) (b.subst h)
  | .casesOr a b c => .casesOr (a.subst h) (b.subst h) (c.subst h)
  | .refl ht => .refl (ht.subst h)
  | .symm a => .symm (a.subst h)
  | .trans a b => .trans (a.subst h) (b.subst h)
  | .substEq hs ht a hp b => by
    rw [Tope.subst_inst]
    refine .substEq (hs.subst h) (ht.subst h) (a.subst h) (hp.subst (h.lift _)) ?_
    rw [← Tope.subst_inst]
    exact b.subst h
  | .unit ht => .unit (ht.subst h)
  | .betaFst hs ht => .betaFst (hs.subst h) (ht.subst h)
  | .betaSnd hs ht => .betaSnd (hs.subst h) (ht.subst h)
  | .eta ht => .eta (ht.subst h)
  | .rule a fit ds => by
    rw [Tope.subst_comp]
    refine .rule a (fit.comp h) ?_
    intro q i
    rw [← Tope.subst_comp]
    exact (ds q i).subst h

variable {Φ : TopeCtx S n} {p : Tope S n}

def rename (d : Deriv T Ξ Φ p) (h : TypedRen Ξ Υ r) :
    Deriv T Υ (TopeCtx.rename r Φ) (p.rename r) :=
  d.subst h.toSub

def weakenPoint (d : Deriv T Ξ Φ p) (I : Cube S) :
    Deriv T (Ξ.push I) (TopeCtx.rename Ren.weaken Φ) (p.rename Ren.weaken) :=
  d.rename (.weaken Ξ I)

def inst {I : Cube S} {s : Point S n} {Φ : TopeCtx S (n+1)} {p : Tope S (n+1)}
    (d : Deriv T (Ξ.push I) Φ p) (hs : Typed Ξ s I) :
    Deriv T Ξ (TopeCtx.subst (.single s) Φ) (p.inst s) :=
  d.subst (.single hs)

def exchangePoints {I J : Cube S} {Φ : TopeCtx S (n+2)} {p : Tope S (n+2)}
    (d : Deriv T ((Ξ.push I).push J) Φ p) :
    Deriv T ((Ξ.push J).push I) (TopeCtx.rename Ren.exchange Φ) (p.rename Ren.exchange) :=
  d.rename (.exchange Ξ I J)

def contractPoints {I : Cube S} {Φ : TopeCtx S (n+2)} {p : Tope S (n+2)}
    (d : Deriv T ((Ξ.push I).push I) Φ p) :
    Deriv T (Ξ.push I) (TopeCtx.rename Ren.contract Φ) (p.rename Ren.contract) :=
  d.rename (.contract Ξ I)

end Deriv

variable {Φ : TopeCtx S n} {p : Tope S n}

def Sequent.subst (d : Sequent T Ξ Φ p) (h : TypedSub Ξ Υ σ) :
    Sequent T Υ (TopeCtx.subst σ Φ) (p.subst σ) :=
  ⟨d.context.subst h, d.proof.subst h⟩

def Sequent.rename (d : Sequent T Ξ Φ p) (h : TypedRen Ξ Υ r) :
    Sequent T Υ (TopeCtx.rename r Φ) (p.rename r) :=
  d.subst h.toSub

theorem Entails.subst (d : Entails T Ξ Φ p) (h : TypedSub Ξ Υ σ) :
    Entails T Υ (TopeCtx.subst σ Φ) (p.subst σ) :=
  d.elim fun e => ⟨e.subst h⟩

theorem Entails.rename (d : Entails T Ξ Φ p) (h : TypedRen Ξ Υ r) :
    Entails T Υ (TopeCtx.rename r Φ) (p.rename r) :=
  d.subst h.toSub

end RSTT
