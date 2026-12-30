import Foundation.RSTT.Simplicial.Yoneda.TargetEvaluation

/-!
# Naturality of Yoneda in the target (RS 9.2)

Transport commutes with a fiberwise map by RS 8.17. Abstracting over
an arrow, its target object and the element of the source fiber yields
a path of functions using weak ordinary function extensionality.
-/
namespace RSTT.Simplicial.Segal.Yoneda.Target

variable {decls : List (Arity sig)}
open Ordinary InitialFiber

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D : Ty sig n m} {P Q : Ty sig n (m+1)} {a x f g h u : Tm sig n m}


variable (c : Covariant B Γ A P) (d : Covariant B Γ A Q)
  (k : HasType B Γ h (fiberMap A P Q)) (t : HasType B Γ a A)
  (v : HasType B Γ u (fiberAt P a))
include c d k t v

def onEdge (r : Edge B Γ A a x f) :
    Path B Γ (fiberAt Q x)
      (((pasted h (send c.proof.term u)).app x).app f)
      (((send d.proof.term ((h.app a).app u)).app x).app f) :=
  let lhs := (pastedAt k (sendTyped c t v) r).trans
    ((fiberComponent k r.tgt).arrowCongr (sendAt c t v r))
  let rhs := sendAt d t ((fiberComponent k t).applyArrow v) r
  (c.natural d k r v).changeEnds lhs.sym rhs.sym

def onObject (s : HasType B Γ x A) (w : WeakFunext B Γ) :
    Path B Γ ((hom A a x).arrow (fiberAt Q x))
      ((pasted h (send c.proof.term u)).app x)
      ((send d.proof.term ((h.app a).app u)).app x) := by
  let i := homForm t s
  let lhs := mapAt (pastedTyped k (sendTyped c t v)) s
  let rhs := mapAt (sendTyped d t ((fiberComponent k t).applyArrow v)) s
  apply Functions.ext w lhs rhs
  simp only [Tm.expand, Tm.sub, pasted_sub, send_sub, fiberAt, Ty.inst_sub]
  exact onEdge (c.wk i) (d.wk i) (wkMap k i) (t.wk i) (wkVal v i) (generic t s)

def onValue (w : WeakFunext B Γ) :
    Path B Γ (maps A a Q) (pasted h (send c.proof.term u))
      (send d.proof.term ((h.app a).app u)) := by
  let i := t.regular.out
  let lhs := pastedTyped k (sendTyped c t v)
  let rhs := sendTyped d t ((fiberComponent k t).applyArrow v)
  have p := onObject (c.wk i) (d.wk i) (wkMap k i) (t.wk i)
    (wkVal v i) i.newest (w.wk i)
  rw [fiberAt, Ty.reopen] at p
  apply Functions.ext w lhs rhs
  simp only [Tm.expand, pasted_sub, send_sub, Tm.sub]
  exact p

def yonAt (w : WeakFunext B Γ) :
    Path B Γ (maps A a Q) ((post h).app ((yon c.proof.term).app u))
      ((yon d.proof.term).app ((h.app a).app u)) :=
  let lhs := ((postTyped k t).arrowCongr (yonBeta c t v)).trans
    (postBeta k t (sendTyped c t v))
  let rhs := yonBeta d t ((fiberComponent k t).applyArrow v)
  (onValue c d k t v w).changeEnds lhs.sym rhs.sym

omit v in
/-- The second equality of RS 9.2, in the internal identity type. -/
def yonedaSquare (w : WeakFunext B Γ) :
    Path B Γ ((fiberAt P a).arrow (maps A a Q))
      (.compose (post h) (yon c.proof.term)) (.compose (yon d.proof.term) (h.app a)) := by
  let i := c.family.instantiate t.regular.ctx t
  let F := yonTyped c t
  let G := postTyped k t
  let H := fiberComponent k t
  let K := yonTyped d t
  let l := ((G.wkArrow i).applyArrow F.expand).expandLam
  let r := ((K.wkArrow i).applyArrow H.expand).expandLam
  have b := i.newest
  rw [Ty.inst_sub] at b
  have p := yonAt (c.wk i) (d.wk i) (wkMap k i) (t.wk i) b (w.wk i)
  apply Functions.ext w (F.composeArrow G) (H.composeArrow K)
  refine Witness.changeEnds ?_ l.sym r.sym
  simp only [Tm.expand, Tm.sub, yon_sub, post_sub, maps_sub]
  exact p

end RSTT.Simplicial.Segal.Yoneda.Target
