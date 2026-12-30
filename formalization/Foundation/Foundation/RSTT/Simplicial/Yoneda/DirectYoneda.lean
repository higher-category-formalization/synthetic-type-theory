import Foundation.RSTT.Simplicial.Yoneda.DependentYoneda

/-!
# Yoneda from the connection square

The rows of the connection supply a dependent edge over f from the
identity to f for every base. Mapping this edge by a section proves the
recovery equation without first proving covariance of the representable.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {x f g a : Tm sig n m} {P : Ty sig n (m+1)}

namespace Yoneda.Direct
open InitialFiber

def rows (r : Edge B Γ A a x f) :
    HasType B Γ (.extLam line (Connection.row (f.ps .weaken) (.var 0)))
      (overHom (through (outgoing A a) f.openSection) (identity a) f) := by
  have k : HasType B Γ f (fiberAt (outgoing A a) x) := by
    rw [fiberAt, outgoing_inst]; exact r.arrow
  apply (edgeAlong (outForm r.src) r (idValue r.src)).arrow k
  · rw [through, Connection.outgoing_ps, outgoing_inst]
    exact (Connection.rowEdge (r.enter line) (.var 0)).arrow
  · rw [through, Connection.outgoing_ps, outgoing_inst, identity_ps]
    exact Connection.rowZero (r.enter lo) (.var 0) (genericMember r.src.regular.ctx.wf lo)
  · rw [through, Connection.outgoing_ps, outgoing_inst]
    exact Connection.rowOne (r.enter hi) (.var 0) (genericMember r.src.regular.ctx.wf hi)

def component (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (j : HasType B Γ g (maps A a P)) (r : Edge B Γ A a x f) :
    Path B Γ (fiberAt P x) (action c.proof.term f (atId a g)) ((g.app x).app f) := by
  have k : HasType B Γ f (fiberAt (outgoing A a) x) := by
    rw [fiberAt, outgoing_inst]; exact r.arrow
  exact c.classify r (value t j) ((mapAt j r.tgt).applyArrow r.arrow)
    (mapOver c.family j r (idValue t) k (rows r))

def atObject (c : Covariant B Γ A P) (t : HasType B Γ a A) (j : HasType B Γ g (maps A a P))
    (s : HasType B Γ x A) (w : WeakFunext B Γ) :
    Path B Γ ((hom A a x).arrow (fiberAt P x)) (transportMap c.proof.term (atId a g)) (g.app x) := by
  let h := homForm t s
  have q := component (c.wk h) (t.wk h) (weakenMap j h) (generic t s)
  rw [← atId_sub, fiberAt, ← Ty.inst_sub] at q
  let v := value t j
  exact Functions.ext w (actionTyped c t v s) (mapAt j s)
    (q.changeEnds (actionBeta c t v s).sym (.refl (mapAt j s).expand))

def recoverSend (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (j : HasType B Γ g (maps A a P)) (w : WeakFunext B Γ) :
    Path B Γ (maps A a P) (send c.proof.term (atId a g)) g := by
  let v := value t j
  refine Functions.ext w (sendTyped c t v) j ?_
  let d := t.regular.out
  have i := atObject (c.wk d) (t.wk d) (weakenMap j d) d.newest (w.wk d)
  rw [fiberAt, Ty.reopen, ← atId_sub] at i
  exact i.changeEnds (sendBody c t v).expandLam.sym (.refl j.expand)

def recover (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (j : HasType B Γ g (maps A a P)) (w : WeakFunext B Γ) :
    Path B Γ (maps A a P) ((yon c.proof.term).app ((evid a).app g)) g :=
  let e := ((yonTyped c t).arrowCongr (evalBeta c.family t j)).trans (yonBeta c t (value t j))
  e.toPath.concat (recoverSend c t j w)

/-- The same two maps as in 9.1 work for an arbitrary base type. -/
def inverse (c : Covariant B Γ A P) (t : HasType B Γ a A) (w : WeakFunext B Γ) :
    Inverse B Γ (maps A a P) (fiberAt P a) (evid a) (yon c.proof.term) := by
  let i := form c.family t
  let j := c.family.instantiate t.regular.ctx t
  have u := i.newest
  have v := j.newest
  rw [maps_sub] at u
  rw [Ty.inst_sub] at v
  apply Functions.inverse w (evaluation c.family t) (yonTyped c t)
  · rw [Tm.expand, yon_sub, evid_sub, maps_sub]
    exact recover (c.wk i) (t.wk i) u (w.wk i)
  · rw [Tm.expand, yon_sub, evid_sub, fiberAt, Ty.inst_sub]
    exact compute (c.wk j) (t.wk j) v

/-- The forward direction of 9.10 uses only pointwise invertibility and
covariance of the target. The reverse direction is already Yoneda.universalYon. -/
def represented (c : Covariant B Γ A P) (t : HasType B Γ a A)
    (j : HasType B Γ g (maps A a P)) (e : Witness B Γ (pointwise A a P g)) (w : WeakFunext B Γ) :
    Witness B Γ (isInitial (.sigma A P) (.pair a (atId a g))) := by
  let h := t.regular.out
  have k := e.wk h
  rw [pointwise_sub] at k
  let l := c.wk h
  let b := t.wk h
  let s := h.newest
  let i := weakenMap j h
  let p := atObject l b i s (w.wk h)
  let d := l.family.instantiate b.regular.ctx s
  let q := Witness.moveEquiv (homForm b s) d p.reverse (pointwiseAt k s)
  let v := value b i
  have z := toInitial l b v s (actionBeta l b v s) q
  rw [← atId_sub] at z
  exact pairInitial c.family t (value t j) z

end Yoneda.Direct
end RSTT.Simplicial.Segal
