import Foundation.RSTT.Simplicial.Yoneda.InitialAction
import Foundation.RSTT.Simplicial.Yoneda.InitialObject
import Foundation.RSTT.Simplicial.Covariant.RepresentableAction

/-! The two maps in RS 9.1, with their open computation rules. -/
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

def maps (A : Ty sig n m) (a : Tm sig n m) (P : Ty sig n (m+1)) :=
  fiberMap A (outgoing A a) P

def atId (a g : Tm sig n m) := (g.app a).app (identity a)
def evid (a : Tm sig n m) := Tm.lam (atId (a.sub TSub.shift) (.var 0))
def send (c u : Tm sig n m) := Tm.lam (transportMap (c.sub TSub.shift) (u.sub TSub.shift))
def yon (c : Tm sig n m) := Tm.lam (send (c.sub TSub.shift) (.var 0))

theorem maps_sub (A : Ty sig n m) (a : Tm sig n m) (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (maps A a P).sub σ = maps (A.sub σ) (a.sub σ) (P.sub (TSub.lift σ)) := by
  rw [maps, fiberMap_sub, outgoing_sub]; rfl

theorem atId_sub (a g : Tm sig n m) (σ : TSub sig n m l) :
    (atId a g).sub σ = atId (a.sub σ) (g.sub σ) := by
  rw [atId, Tm.sub, Tm.sub, identity_sub]; rfl

theorem evid_sub (a : Tm sig n m) (σ : TSub sig n m l) :
    (evid a).sub σ = evid (a.sub σ) := by
  rw [evid, Tm.sub, atId_sub, Tm.shift_sub]; rfl

theorem send_sub (c u : Tm sig n m) (σ : TSub sig n m l) :
    (send c u).sub σ = send (c.sub σ) (u.sub σ) := by
  rw [send, Tm.sub, transportMap_sub, Tm.shift_sub, Tm.shift_sub]; rfl

theorem yon_sub (c : Tm sig n m) (σ : TSub sig n m l) :
    (yon c).sub σ = yon (c.sub σ) := by
  rw [yon, Tm.sub, send_sub, Tm.shift_sub]; rfl

def form (p : IsType B (Γ.snoc A) P) (t : HasType B Γ a A) : IsType B Γ (maps A a P) :=
  .piF t.regular.out ((outForm t).arr p)

def mapAt (j : HasType B Γ g (maps A a P)) (s : HasType B Γ x A) :
    HasType B Γ (g.app x) ((hom A a x).arrow (fiberAt P x)) := by
  have h := fiberComponent j s
  rw [fiberAt, outgoing_inst] at h
  exact h

def value (t : HasType B Γ a A) (j : HasType B Γ g (maps A a P)) :
    HasType B Γ (atId a g) (fiberAt P a) :=
  (mapAt j t).applyArrow (idEdge t).arrow

def valueBody (p : IsType B (Γ.snoc A) P) (t : HasType B Γ a A) :
    HasType B (Γ.snoc (maps A a P)) (atId (a.sub TSub.shift) (.var 0))
      ((fiberAt P a).sub TSub.shift) := by
  let L := form p t
  have j := L.newest
  rw [maps_sub] at j
  rw [fiberAt, Ty.inst_sub]
  exact value (t.wk L) j

def evaluation (p : IsType B (Γ.snoc A) P) (t : HasType B Γ a A) :
    HasType B Γ (evid a) ((maps A a P).arrow (fiberAt P a)) :=
  .lam (form p t) (valueBody p t)

def evalBeta (p : IsType B (Γ.snoc A) P) (t : HasType B Γ a A) (j : HasType B Γ g (maps A a P)) :
    TmEq B Γ (.app (evid a) g) (atId a g) (fiberAt P a) := by
  have e := Derivation.piBeta (form p t) (valueBody p t) j
  rw [Ty.drop_inst, atId_sub, Tm.drop_inst] at e
  exact e

variable (c : Covariant B Γ A P) (t : HasType B Γ a A)
include c t

def sendBody (v : HasType B Γ u (fiberAt P a)) :
    HasType B (Γ.snoc A) (transportMap (c.proof.term.sub TSub.shift) (u.sub TSub.shift))
      ((outgoing A a).arrow P) := by
  let h := t.regular.out
  have e := actionTyped (c.wk h) (t.wk h) (wkVal v h) h.newest
  rw [fiberAt, Ty.reopen] at e
  exact e

def sendTyped (v : HasType B Γ u (fiberAt P a)) :
    HasType B Γ (send c.proof.term u) (maps A a P) :=
  .lam t.regular.out (sendBody c t v)

def sendBeta (v : HasType B Γ u (fiberAt P a)) (s : HasType B Γ x A) :
    TmEq B Γ ((send c.proof.term u).app x) (transportMap c.proof.term u)
      ((hom A a x).arrow (fiberAt P x)) := by
  have e := Derivation.piBeta t.regular.out (sendBody c t v) s
  rw [Ty.arrow_sub, outgoing_inst, transportMap_sub, Tm.drop_inst, Tm.drop_inst] at e
  exact e

def sendAt (v : HasType B Γ u (fiberAt P a)) (r : Edge B Γ A a x f) :
    TmEq B Γ (((send c.proof.term u).app x).app f) (action c.proof.term f u) (fiberAt P x) := by
  have e := (sendBeta c t v r.tgt).appCongr (.refl r.arrow)
  rw [Ty.drop_inst] at e
  exact e.trans (actionAt c t v r.tgt r.arrow)

def yonBody : HasType B (Γ.snoc (fiberAt P a)) (send (c.proof.term.sub TSub.shift) (.var 0))
    ((maps A a P).sub TSub.shift) := by
  let j := c.family.instantiate t.regular.ctx t
  have v := j.newest
  rw [Ty.inst_sub] at v
  rw [maps_sub]
  exact sendTyped (c.wk j) (t.wk j) v

def yonTyped : HasType B Γ (yon c.proof.term) ((fiberAt P a).arrow (maps A a P)) :=
  .lam (c.family.instantiate t.regular.ctx t) (yonBody c t)

def yonBeta (v : HasType B Γ u (fiberAt P a)) :
    TmEq B Γ ((yon c.proof.term).app u) (send c.proof.term u) (maps A a P) := by
  have e := Derivation.piBeta v.regular.out (yonBody c t) v
  rw [Ty.drop_inst, send_sub, Tm.drop_inst] at e
  exact e

def compute (v : HasType B Γ u (fiberAt P a)) :
    Path B Γ (fiberAt P a) ((evid a).app ((yon c.proof.term).app u)) u :=
  let e := (evaluation c.family t).arrowCongr (yonBeta c t v)
  let h := (evalBeta c.family t (sendTyped c t v)).trans (sendAt c t v (idEdge t))
  (e.trans h).toPath.concat (c.unit t v)

def componentPath (S : Witness B Γ (isSegal A)) (j : HasType B Γ g (maps A a P))
    (r : Edge B Γ A a x f) :
    Path B Γ (fiberAt P x) (action c.proof.term f (atId a g)) ((g.app x).app f) := by
  let d := Representable.covariant S t
  let e := Representable.atIdentity S d r
  have i : HasType B Γ (identity a) (fiberAt (outgoing A a) a) := by
    rw [fiberAt, outgoing_inst]; exact (idEdge t).arrow
  exact (d.natural c j r i).reverse.concat (e.ap (mapAt j r.tgt))

end Yoneda
end RSTT.Simplicial.Segal
