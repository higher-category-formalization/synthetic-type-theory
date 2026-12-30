import Foundation.RSTT.Simplicial.Yoneda.Yoneda

/-!
# Postcomposition and evaluation (RS 9.2)

The first square is an equality of functions by judgmental β-reduction.
It holds for arbitrary families over an arbitrary type A.
-/
namespace RSTT.Simplicial.Segal.Yoneda.Target

variable {decls : List (Arity sig)}
open Ordinary InitialFiber

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D : Ty sig n m} {P Q : Ty sig n (m+1)} {a x f g h u : Tm sig n m}


def pasted (h g : Tm sig n m) : Tm sig n m :=
  .lam (.compose h.expand g.expand)

def post (h : Tm sig n m) : Tm sig n m :=
  .lam (pasted (h.sub TSub.shift) (.var 0))

theorem pasted_sub (h g : Tm sig n m) (σ : TSub sig n m l) :
    (pasted h g).sub σ = pasted (h.sub σ) (g.sub σ) := by
  rw [pasted, Tm.sub, Tm.compose_sub, Tm.expand_sub, Tm.expand_sub]
  rfl

theorem post_sub (h : Tm sig n m) (σ : TSub sig n m l) :
    (post h).sub σ = post (h.sub σ) := by
  rw [post, Tm.sub, pasted_sub, Tm.shift_sub]
  rfl

def wkMap (k : HasType B Γ h (fiberMap A P Q)) (w : IsType B Γ D) :
    HasType B (Γ.snoc D) (h.sub TSub.shift)
      (fiberMap (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift)) (Q.sub (TSub.lift TSub.shift))) := by
  rw [← fiberMap_sub]
  exact k.wk w

variable (k : HasType B Γ h (fiberMap A P Q))
include k

def pastedTyped (j : HasType B Γ g (maps A a P)) :
    HasType B Γ (pasted h g) (maps A a Q) :=
  .lam j.regular.out.openPi.1 (j.expand.composeArrow k.expand)

def pastedBeta (j : HasType B Γ g (maps A a P)) (s : HasType B Γ x A) :
    TmEq B Γ ((pasted h g).app x) (.compose (h.app x) (g.app x))
      ((hom A a x).arrow (fiberAt Q x)) := by
  have z := Derivation.piBeta j.regular.out.openPi.1 (j.expand.composeArrow k.expand) s
  rw [Ty.arrow_sub, outgoing_inst, Tm.compose_sub, Tm.expand_inst, Tm.expand_inst] at z
  exact z

def pastedAt (j : HasType B Γ g (maps A a P)) (r : Edge B Γ A a x f) :
    TmEq B Γ (((pasted h g).app x).app f) ((h.app x).app ((g.app x).app f)) (fiberAt Q x) := by
  have z := (pastedBeta k j r.tgt).appCongr (.refl r.arrow)
  rw [Ty.drop_inst] at z
  exact z.trans ((mapAt j r.tgt).composeAt (fiberComponent k r.tgt) r.arrow)

variable (t : HasType B Γ a A)
include t

def source : IsType B Γ (maps A a P) := form k.regular.out.openPi.2.openPi.1 t

def postBody :
    HasType B (Γ.snoc (maps A a P)) (pasted (h.sub TSub.shift) (.var 0))
      ((maps A a Q).sub TSub.shift) := by
  have v := (source k t).newest
  rw [maps_sub] at v
  rw [maps_sub]
  exact pastedTyped (wkMap k (source k t)) v

def postTyped :
    HasType B Γ (post h) ((maps A a P).arrow (maps A a Q)) :=
  .lam (source k t) (postBody k t)

def postBeta (j : HasType B Γ g (maps A a P)) :
    TmEq B Γ ((post h).app g) (pasted h g) (maps A a Q) := by
  have z := Derivation.piBeta (source k t) (postBody k t) j
  rw [Ty.drop_inst, pasted_sub, Tm.drop_inst] at z
  exact z

def evalAt (q : IsType B (Γ.snoc A) Q) (j : HasType B Γ g (maps A a P)) :
    TmEq B Γ ((h.app a).app ((evid a).app g)) ((evid a).app ((post h).app g)) (fiberAt Q a) :=
  let lhs := (fiberComponent k t).arrowCongr (evalBeta k.regular.out.openPi.2.openPi.1 t j)
  let rhs := ((evaluation q t).arrowCongr (postBeta k t j)).trans
    ((evalBeta q t (pastedTyped k j)).trans (pastedAt k j (idEdge t)))
  lhs.trans rhs.sym

/-- The first equality of RS 9.2, as an internal judgmental equality. -/
def evaluationSquare (q : IsType B (Γ.snoc A) Q) :
    TmEq B Γ (.compose (h.app a) (evid a)) (.compose (evid a) (post h))
      ((maps A a P).arrow (fiberAt Q a)) := by
  let i := source k t
  have v := i.newest
  rw [maps_sub] at v
  refine .lamEq i ?_
  rw [Tm.sub, evid_sub, post_sub, fiberAt, Ty.inst_sub]
  exact evalAt (wkMap k i) (t.wk i) (familyWk q i) v

end RSTT.Simplicial.Segal.Yoneda.Target
