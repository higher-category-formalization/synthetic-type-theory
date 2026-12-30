import Foundation.RSTT.Yoneda

/-!
# Coefficient maps and the two squares of RS 9.2

Composition uses the raw term of `Target.pasted` with arbitrary input
family. Specializing to an outgoing family recovers postcomposition on
the maps of RS 9.1. All equations below are judgments of the open syntax.
-/

namespace RSTT.Simplicial.Segal.Yoneda.Coefficient

open Ordinary Target

variable {decls : List (Arity sig)} {n m : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E W : Ty sig n m} {P Q R S : Ty sig n (m+1)}
  {a f g h k f' g' : Tm sig n m}

/- Ordinary composition under the binder of a family map. -/

def composeCongr (u : TmEq B Γ f f' (A.arrow D)) (v : TmEq B Γ g g' (D.arrow E)) :
    TmEq B Γ (.compose g f) (.compose g' f') (A.arrow E) := by
  let t := u.regular.out.1.openPi.1
  have b : TmEq B (Γ.snoc A) (g.sub TSub.shift) (g'.sub TSub.shift)
      ((D.arrow E).sub TSub.shift) := v.weaken t.extend
  rw [Ty.arrow_sub] at b
  have c := b.appCongr u.expandEq
  rw [Ty.drop_inst] at c
  exact .lamEq t c

def composeAssoc (u : HasType B Γ f (A.arrow D)) (v : HasType B Γ g (D.arrow E))
    (w : HasType B Γ h (E.arrow W)) :
    TmEq B Γ (.compose (.compose h g) f) (.compose h (.compose g f)) (A.arrow W) := by
  let t := u.regular.out.openPi.1
  have l := (v.wkArrow t).composeAt (w.wkArrow t) u.expand
  rw [← Tm.compose_sub] at l
  let r := (w.wkArrow t).arrowCongr ((v.wkArrow t).applyArrow u.expand).expandLam
  exact .lamEq t (l.trans r.sym)

def leftUnit (u : HasType B Γ f (A.arrow D)) :
    TmEq B Γ (.compose .identity f) f (A.arrow D) :=
  .trans (.lamEq u.regular.out.openPi.1 u.expand.idAt) (.sym (.piEta u))

def rightUnit (u : HasType B Γ f (A.arrow D)) :
    TmEq B Γ (.compose f .identity) f (A.arrow D) :=
  let t := u.regular.out.openPi.1
  .trans (.lamEq t ((u.wkArrow t).arrowCongr t.newest.idAt)) (.sym (.piEta u))

/- Pointwise composition of coefficients. -/

def ident : Tm sig n m := .lam .identity

def identTyped (p : IsType B (Γ.snoc A) P) :
    HasType B Γ ident (fiberMap A P P) :=
  .lam p.regular.ctx.openCtx.2 (.lam p p.newest)

def compose (u : HasType B Γ f (fiberMap A P Q)) (v : HasType B Γ g (fiberMap A Q R)) :
    HasType B Γ (pasted g f) (fiberMap A P R) :=
  .lam u.regular.out.openPi.1 (u.expand.composeArrow v.expand)

/-- The component of the composite is the composite of the components. -/
def component (u : HasType B Γ f (fiberMap A P Q)) (v : HasType B Γ g (fiberMap A Q R))
    (t : HasType B Γ a A) :
    TmEq B Γ ((pasted g f).app a) (.compose (g.app a) (f.app a))
      ((fiberAt P a).arrow (fiberAt R a)) := by
  have e := Derivation.piBeta t.regular.out (u.expand.composeArrow v.expand) t
  rw [Ty.arrow_sub, Tm.compose_sub, Tm.expand_inst, Tm.expand_inst] at e
  exact e

def identLeft (u : HasType B Γ f (fiberMap A P Q)) (q : IsType B (Γ.snoc A) Q) :
    TmEq B Γ (pasted ident f) f (fiberMap A P Q) :=
  let i : HasType B (Γ.snoc A) .identity (Q.arrow Q) := .lam q q.newest
  let e := composeCongr (.refl u.expand) i.expandLam
  .trans (.lamEq u.regular.out.openPi.1 (e.trans (leftUnit u.expand))) (.sym (.piEta u))

def identRight (u : HasType B Γ f (fiberMap A P Q)) :
    TmEq B Γ (pasted f ident) f (fiberMap A P Q) :=
  let p := u.regular.out.openPi.2.openPi.1
  let i : HasType B (Γ.snoc A) .identity (P.arrow P) := .lam p p.newest
  let e := composeCongr i.expandLam (.refl u.expand)
  .trans (.lamEq u.regular.out.openPi.1 (e.trans (rightUnit u.expand))) (.sym (.piEta u))

def assoc (u : HasType B Γ f (fiberMap A P Q)) (v : HasType B Γ g (fiberMap A Q R))
    (w : HasType B Γ h (fiberMap A R S)) :
    TmEq B Γ (pasted (pasted h g) f) (pasted h (pasted g f)) (fiberMap A P S) :=
  let l := composeCongr (.refl u.expand) (v.expand.composeArrow w.expand).expandLam
  let r := composeCongr (u.expand.composeArrow v.expand).expandLam (.refl w.expand)
  .lamEq u.regular.out.openPi.1 (l.trans ((composeAssoc u.expand v.expand w.expand).trans r.sym))

/- Postcomposition on maps out of the representable. -/

def postIdent (p : IsType B (Γ.snoc A) P) (t : HasType B Γ a A) :
    TmEq B Γ (Target.post ident) .identity ((maps A a P).arrow (maps A a P)) := by
  let i := form p t
  have j := i.newest
  rw [maps_sub] at j
  refine .lamEq i ?_
  rw [maps_sub]
  exact identLeft j (familyWk p i)

def postComposeAt (u : HasType B Γ h (fiberMap A P Q)) (v : HasType B Γ k (fiberMap A Q R))
    (t : HasType B Γ a A) (j : HasType B Γ f (maps A a P)) :
    TmEq B Γ (pasted (pasted k h) f) ((Target.post k).app ((Target.post h).app f)) (maps A a R) :=
  let e := ((postTyped v t).arrowCongr (postBeta u t j)).trans (postBeta v t (pastedTyped u j))
  (assoc j u v).trans e.sym

def postCompose (u : HasType B Γ h (fiberMap A P Q)) (v : HasType B Γ k (fiberMap A Q R))
    (t : HasType B Γ a A) :
    TmEq B Γ (Target.post (pasted k h)) (.compose (Target.post k) (Target.post h))
      ((maps A a P).arrow (maps A a R)) := by
  let i := source u t
  have j := i.newest
  rw [maps_sub] at j
  refine .lamEq i ?_
  rw [pasted_sub, Target.post_sub, Target.post_sub, maps_sub]
  exact postComposeAt (wkMap u i) (wkMap v i) (t.wk i) j

/- The composite squares retain the two levels of equality in RS 9.2. -/

/-- The evaluation square is judgmental for arbitrary coefficients. -/
def evaluationComposite (u : HasType B Γ h (fiberMap A P Q))
    (v : HasType B Γ k (fiberMap A Q R)) (t : HasType B Γ a A) (r : IsType B (Γ.snoc A) R) :
    TmEq B Γ (.compose (.compose (k.app a) (h.app a)) (evid a))
      (.compose (evid a) (.compose (Target.post k) (Target.post h))) ((maps A a P).arrow (fiberAt R a)) :=
  let p := u.regular.out.openPi.2.openPi.1
  let l := composeCongr (.refl (evaluation p t)) (component u v t).sym
  let z := composeCongr (postCompose u v t) (.refl (evaluation r t))
  l.trans ((evaluationSquare (compose u v) t r).trans z)

/-- Naturality of the inverse for a composite uses covariance at the two
endpoints only. The intermediate family Q need not carry a lift operation. -/
def yonedaComposite (c : Covariant B Γ A P) (d : Covariant B Γ A R)
    (u : HasType B Γ h (fiberMap A P Q)) (v : HasType B Γ k (fiberMap A Q R))
    (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Path B Γ ((fiberAt P a).arrow (maps A a R))
      (.compose (.compose (Target.post k) (Target.post h)) (yon c.proof.term))
      (.compose (yon d.proof.term) (.compose (k.app a) (h.app a))) :=
  (yonedaSquare c d (compose u v) t w).changeEnds
    (composeCongr (.refl (yonTyped c t)) (postCompose u v t))
    (composeCongr (component u v t) (.refl (yonTyped d t)))

end RSTT.Simplicial.Segal.Yoneda.Coefficient
