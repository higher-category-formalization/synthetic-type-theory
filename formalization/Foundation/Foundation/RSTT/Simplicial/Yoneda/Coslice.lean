import Foundation.RSTT.Simplicial.Yoneda.Representability
import Foundation.RSTT.Simplicial.Yoneda.Connection

/-!
# The coslice has an initial object (RS 9.8)

Use the fiber comparison behind 9.10. The component at x of the
transformation represented by the identity is homotopic to the
identity on hom(a,x), by 8.14 and the right unit. This avoids any
identification of the moving first component with a fixed arrow.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

variable {Q : Ty sig n (m+1)} {w : Tm sig n m}

namespace Yoneda
open InitialFiber

def coslice (A : Ty sig n m) (a : Tm sig n m) := Ty.sigma A (outgoing A a)
def root (a : Tm sig n m) := Tm.pair a (identity a)

def idValue (t : HasType B Γ a A) : HasType B Γ (identity a) (fiberAt (outgoing A a) a) := by
  rw [fiberAt, outgoing_inst]
  exact (idEdge t).arrow

def rootTyped (t : HasType B Γ a A) : HasType B Γ (root a) (coslice A a) :=
  .pair t.regular.out (outForm t) t (idValue t)

theorem root_sub (a : Tm sig n m) (σ : TSub sig n m l) :
    (root a).sub σ = root (a.sub σ) := by rw [root, Tm.sub, identity_sub]; rfl

theorem coslice_sub (A : Ty sig n m) (a : Tm sig n m) (σ : TSub sig n m l) :
    (coslice A a).sub σ = coslice (A.sub σ) (a.sub σ) := by rw [coslice, Ty.sub, outgoing_sub]; rfl

def transportId (c : Covariant B Γ A (outgoing A a)) (S : Witness B Γ (isSegal A))
    (t : HasType B Γ a A) (s : HasType B Γ x A) (w : WeakFunext B Γ) :
    Path B Γ ((hom A a x).arrow (hom A a x)) (transportMap c.proof.term (identity a)) .identity := by
  let h := homForm t s
  let r := generic t s
  let v := t.wk h
  let d : Covariant B (Γ.snoc (hom A a x)) (A.sub TSub.shift)
      (outgoing (A.sub TSub.shift) (a.sub TSub.shift)) :=
    ⟨outForm v, ⟨c.proof.term.sub TSub.shift, by
      rw [← outgoing_sub, ← isCovariant_sub]; exact c.proof.typed.wk h⟩⟩
  have l := Representable.atIdentity (wkSegal S h) d r
  have f := actionTyped c t (idValue t) s
  have e := actionBeta c t (idValue t) s
  rw [fiberAt, outgoing_inst] at f e
  rw [← hom_sub, ← identity_sub] at l
  exact Functions.ext w f (.lam h h.newest) (l.changeEnds e.sym h.newest.expandLam.sym)

def initialAtTarget (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A)
    (s : HasType B Γ x A) (w : WeakFunext B Γ) :
    Witness B Γ (atTargets A (outgoing A a) a (identity a) x) := by
  let c := Representable.covariant S t
  let h := homForm t s
  apply toInitial c t (idValue t) s (actionBeta c t (idValue t) s)
  rw [fiberAt, outgoing_inst]
  exact Witness.moveEquiv h h (transportId c S t s w).reverse (identityEquiv h)

def lemma98 (S : Witness B Γ (isSegal A)) (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Witness B Γ (isInitial (coslice A a) (root a)) := by
  let h := t.regular.out
  refine pairInitial (outForm t) t (idValue t) ?_
  rw [outgoing_sub, identity_sub]
  exact initialAtTarget (wkSegal S h) (t.wk h) h.newest (w.wk h)

end Yoneda
end RSTT.Simplicial.Segal
