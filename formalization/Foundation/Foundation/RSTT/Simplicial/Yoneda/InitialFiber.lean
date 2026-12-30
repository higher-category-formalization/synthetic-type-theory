import Foundation.RSTT.Simplicial.Yoneda.InitialHom
import Foundation.RSTT.Simplicial.Yoneda.InitialAction

/-!
# The fibers of transport as arrows in a total type (RS 9.10)

The map may be any ordinary map k computing transport on the generic
arrow. Each direction uses RS 8.15 and 4.3, in opposite orders.
-/
namespace RSTT.Simplicial.Segal.InitialFiber

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}
  {P Q : Ty sig n (m+1)}

def paths (D : Ty sig n m) (c u v : Tm sig n m) : Ty sig n (m+1) :=
  .path (D.sub TSub.shift) (action (c.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    (v.sub TSub.shift)

def encode (c : Covariant B Γ A P) (F : Edge B Γ A x y f)
    (U : HasType B Γ u (fiberAt P x)) (V : HasType B Γ v (fiberAt P y)) :
    HasType B Γ (.pathMap (fiberAt P y) (action c.proof.term f u) (toTarget (through P f.openSection) u)
      (.extLam line (chosenLift c.proof.term f u).openSection) v)
      ((Ty.path (fiberAt P y) (action c.proof.term f u) v).arrow
        (overHom (through P f.openSection) u v)) := by
  rw [← toTarget_inst]
  exact (edgeAlong c.family F U).family.pathMap (c.act F U)
    (by rw [toTarget_inst]; exact c.trans F U) V

variable (c : Covariant B Γ A P) (X : HasType B Γ x A) (U : HasType B Γ u (fiberAt P x))
  (Y : HasType B Γ y A) (V : HasType B Γ v (fiberAt P y))
  (β : TmEq B (Γ.snoc (hom A x y)) k.expand
    (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    ((fiberAt P y).sub TSub.shift))
include c X U Y V

include β in
def comparison :
    TyEq B Γ ((hom A x y).fiber (fiberAt P y) k v)
      (.sigma (hom A x y) (paths (fiberAt P y) c.proof.term u v)) :=
  let t := homForm X Y
  .sigmaEq t (.tyRefl t) (.pathEq (.tyRefl (V.regular.out.wk t)) β (.refl (V.wk t)))

def pathsForm :
    IsType B (Γ.snoc (hom A x y)) (paths (fiberAt P y) c.proof.term u v) :=
  let t := homForm X Y
  .pathF (V.regular.out.wk t) (actionBody c X U Y) (V.wk t)

def fieldsForm : IsType B (Γ.snoc (hom A x y)) (fields P u v) :=
  let t := homForm X Y
  ((edgeAlong (c.wk t).family (generic X Y) (wkVal U t)).both (wkVal V t)).form

def toHom (β : TmEq B (Γ.snoc (hom A x y)) k.expand
    (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    ((fiberAt P y).sub TSub.shift))
    (h : Contr B Γ ((hom A x y).fiber (fiberAt P y) k v)) :
    Contr B Γ (hom (.sigma A P) (.pair x u) (.pair y v)) := by
  let t := homForm X Y
  have a := encode (c.wk t) (generic X Y) (wkVal U t) (wkVal V t)
  have e := (c.wk t).encodeEquiv (generic X Y) (wkVal U t) (wkVal V t)
  have r := h.convertContr (comparison c X Y V β)
  unfold paths fiberAt at r
  rw [Ty.inst_sub] at r
  exact combine c.family X U Y V (Totals.transfer (fieldsForm c X U Y V) a e r)

def toFiber (β : TmEq B (Γ.snoc (hom A x y)) k.expand
    (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    ((fiberAt P y).sub TSub.shift))
    (h : Contr B Γ (hom (.sigma A P) (.pair x u) (.pair y v))) :
    Contr B Γ ((hom A x y).fiber (fiberAt P y) k v) := by
  let t := homForm X Y
  let e := (c.wk t).classifyEquiv (generic X Y) (wkVal U t) (wkVal V t)
  have w := pathsForm c X U Y V
  have q := comparison c X Y V β
  unfold paths fiberAt at w q
  rw [Ty.inst_sub] at w q
  exact (Totals.transfer w e.1.typed e.2 (split c.family X U Y V h)).convertContr (.tySym q)

omit c X U Y V in
def atTargets (A : Ty sig n m) (P : Ty sig n (m+1)) (x u y : Tm sig n m) :=
  Ty.pi (fiberAt P y) (hom ((Ty.sigma A P).sub TSub.shift)
    (.pair (x.sub TSub.shift) (u.sub TSub.shift)) (.pair (y.sub TSub.shift) (.var 0))).isContr

omit V U in
def betaWk (β : TmEq B (Γ.snoc (hom A x y)) k.expand
    (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    ((fiberAt P y).sub TSub.shift)) (W : IsType B Γ D) :
    TmEq B ((Γ.snoc D).snoc (hom (A.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)))
      (k.sub TSub.shift).expand
      (action ((c.proof.term.sub TSub.shift).sub TSub.shift) (.var 0)
        ((u.sub TSub.shift).sub TSub.shift))
      ((fiberAt (P.sub (TSub.lift TSub.shift)) (y.sub TSub.shift)).sub TSub.shift) := by
  let t := (homForm X Y).wk W
  have e := β.replaceEq ((TypedSubst.shift W.extend).lift t.extend (.tyRefl t))
  simp only [hom_sub, Tm.expand_sub, action_sub, Tm.shift_sub, Ty.shift_sub] at e
  simp only [fiberAt, Ty.inst_sub] at e ⊢
  exact e

omit V in
def toInitial (β : TmEq B (Γ.snoc (hom A x y)) k.expand
    (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    ((fiberAt P y).sub TSub.shift))
    (h : Witness B Γ ((hom A x y).isEquiv (fiberAt P y) k)) :
    Witness B Γ (atTargets A P x u y) := by
  let D := c.family.instantiate X.regular.ctx Y
  have a := h.wk D
  have b := D.newest
  rw [Ty.isEquiv_sub, hom_sub, fiberAt, Ty.inst_sub] at a
  rw [Ty.inst_sub] at b
  exact (toHom (c.wk D) (X.wk D) (wkVal U D) (Y.wk D) b (betaWk c X Y β D) (a.atFiber b)).lam

omit V in
def toEquiv (β : TmEq B (Γ.snoc (hom A x y)) k.expand
    (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    ((fiberAt P y).sub TSub.shift))
    (h : Witness B Γ (atTargets A P x u y)) :
    Witness B Γ ((hom A x y).isEquiv (fiberAt P y) k) := by
  let D := c.family.instantiate X.regular.ctx Y
  have b := D.newest
  rw [Ty.inst_sub] at b
  rw [Ty.isEquiv, hom_sub, fiberAt, Ty.inst_sub]
  exact (toFiber (c.wk D) (X.wk D) (wkVal U D) (Y.wk D) b (betaWk c X Y β D)
    h.typed.expand.witness).lam

end RSTT.Simplicial.Segal.InitialFiber
