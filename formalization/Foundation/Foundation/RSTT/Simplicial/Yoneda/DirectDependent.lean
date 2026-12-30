import Foundation.RSTT.Simplicial.Yoneda.DirectYoneda

/-!
# The based arrow object contracts to the identity

Use the connection of RS (9.9) itself to transport an element. The
identity arrow gives a constant connection, by the two face rules.
No contractibility of homs in the coslice is assumed.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {x f g a u : Tm sig n m} {P : Ty sig n (m+1)}
  {Δ : Ctx sig n l} {σ : TSub sig n m l}

namespace Yoneda.Direct

def squareId (t : HasType B Γ a A) {i j : Point sig n}
    (hi : Typed B.cube i interval) (hj : Typed B.cube j interval) :
    TmEq B Γ (Connection.square (identity a) i j) a A := by
  let w := t.regular.ctx.wf
  let r := idEdge t
  let v := Connection.pieces r hi hj
  let l := leForm hi hj
  let k := leForm hj hi
  exact .localEq v.cover v.paste t
    (((Connection.pieces (r.add l) hi hj).betaL (bySlot (w.cons l) .here)).trans
      (idBeta (r.add l).src hi))
    (((Connection.pieces (r.add k) hi hj).betaR (bySlot (w.cons k) .here)).trans
      (idBeta (r.add k).src hj))

def rowId (t : HasType B Γ a A) {i : Point sig n} (hi : Typed B.cube i interval) :
    TmEq B Γ (Connection.row (identity a) i) (identity a) (hom A a ((identity a).eval i)) := by
  let r := idEdge t
  let q := BaseMap.enter (B := B) t.regular.ctx.wf line
  apply (homData t (r.eval hi)).congr _ (Connection.rowBoundary r hi)
  rw [identity_ps]
  exact squareId (r.enter line).src (hi.subst q.typed) (.var 0)

def fixed (t : HasType B Γ a A) : TmEq B Γ (Connection.lift (identity a))
    (identity (root a)) (hom (coslice A a) (root a) (root a)) := by
  let r := idEdge t
  let z := rootTyped t
  let w := t.regular.ctx.wf
  let b := (endpoints z z).unique ((Connection.body r).restrict w ⟨.truth⟩)
    (Connection.low r) (Connection.high r)
  apply (homData z z).congr _ b
  rw [coslice, Ty.ps, Connection.outgoing_ps, root, Tm.ps, Tm.openSection, identity_ps]
  let s := (r.enter line).src
  refine (outForm s).pairCongr (idBeta s (.var 0)) ?_
  rw [outgoing_inst]
  exact rowId s (.var 0)

def sectionOf (c u : Tm sig n m) :=
  Tm.lam (action (c.sub TSub.shift) (Connection.lift (Tm.var 0).snd) (u.sub TSub.shift))

def extend (c : Tm sig n m) :=
  Tm.lam (sectionOf (c.sub TSub.shift) (.var 0))

theorem section_sub (c u : Tm sig n m) (σ : TSub sig n m l) :
    (sectionOf c u).sub σ = sectionOf (c.sub σ) (u.sub σ) := by
  rw [sectionOf, Tm.sub, action_sub, Connection.lift_sub, Tm.shift_sub, Tm.shift_sub]
  rfl

theorem extend_sub (c : Tm sig n m) (σ : TSub sig n m l) :
    (extend c).sub σ = extend (c.sub σ) := by
  rw [extend, Tm.sub, section_sub, Tm.shift_sub]; rfl

variable (c : Covariant B Γ (coslice A a) P) (t : HasType B Γ a A)

def reindex (c : Covariant B Γ (coslice A a) P) (s : TypedSubst B Γ Δ σ) :
    Covariant B Δ (coslice (A.sub σ) (a.sub σ)) (P.sub (TSub.lift σ)) :=
  ⟨by rw [← coslice_sub]; exact (c.sub s).family,
    ⟨c.proof.term.sub σ, by rw [← coslice_sub]; exact (c.sub s).proof.typed⟩⟩

def drop (t : HasType B Γ a A) :
    TypedSubst B Γ ((Γ.snoc A).snoc (outgoing A a)) TSub.dropTwo :=
  (TypedSubst.shift t.regular.out.extend).comp (.shift (outForm t).extend)

def arrow (t : HasType B Γ a A) :
    Edge B ((Γ.snoc A).snoc (outgoing A a)) (A.sub TSub.dropTwo)
      (a.sub TSub.dropTwo) (.var 1) (.var 0) := by
  let p := outForm t
  have u := t.regular.out.newest.wk p
  rw [Judgment.sub, Ty.sub_comp] at u
  refine ⟨t.replace (drop t), u, ?_⟩
  have k := p.newest
  rw [outgoing, hom_sub, Ty.sub_comp, Tm.sub_comp] at k
  exact k

include c t

/-- Work over the generic pair x, f before eliminating it into a single variable. -/
def body (v : HasType B Γ u (fiberAt P (root a))) :
    HasType B ((Γ.snoc A).snoc (outgoing A a))
      (action (c.proof.term.sub TSub.dropTwo) (Connection.lift (.var 0)) (u.sub TSub.dropTwo))
      (P.sub TSub.pack) := by
  have k := v.replace (drop t)
  rw [Judgment.sub, fiberAt, Ty.inst_sub, root_sub] at k
  have z := (reindex c (drop t)).act (Connection.edge (arrow t)) k
  rw [fiberAt, Ty.sub_comp, TSub.lift_one_arg] at z
  exact z

def sectionBody (v : HasType B Γ u (fiberAt P (root a))) :
    HasType B (Γ.snoc (coslice A a)) (action (c.proof.term.sub TSub.shift)
      (Connection.lift (Tm.var 0).snd) (u.sub TSub.shift)) P := by
  have k := c.family.splitBody (body c t v)
  simp only [action_sub, Connection.lift_sub, Tm.sub_comp] at k
  exact k

def sectionTyped (v : HasType B Γ u (fiberAt P (root a))) :
    HasType B Γ (sectionOf c.proof.term u) (.pi (coslice A a) P) :=
  .lam (rootTyped t).regular.out (sectionBody c t v)

def sectionBeta (v : HasType B Γ u (fiberAt P (root a))) (r : Edge B Γ A a x f) :
    TmEq B Γ ((sectionOf c.proof.term u).app (.pair x f))
      (action c.proof.term (Connection.lift f) u) (fiberAt P (.pair x f)) := by
  have y : HasType B Γ f ((outgoing A a).sub (TSub.one x)) := by rw [outgoing_inst]; exact r.arrow
  have e := c.family.sigmaElimBeta (body c t v) r.tgt y
  have j := Derivation.piBeta (rootTyped t).regular.out (sectionBody c t v) (Connection.tgt r)
  simp only [Tm.sigmaElim, action_sub, Connection.lift_sub, Tm.sub_comp] at e
  rw [show TSub.comp TSub.dropTwo (TSub.two x f) = Tm.var from rfl, Tm.sub_id, Tm.sub_id] at e
  rw [action_sub, Connection.lift_sub, Tm.sub_comp, Tm.sub_comp] at j
  exact j.trans e

def extendBody :
    HasType B (Γ.snoc (fiberAt P (root a)))
      (sectionOf (c.proof.term.sub TSub.shift) (.var 0))
      ((Ty.pi (coslice A a) P).sub TSub.shift) := by
  let h := c.family.instantiate t.regular.ctx (rootTyped t)
  have v := h.newest
  rw [Ty.inst_sub, root_sub] at v
  rw [Ty.sub, coslice_sub]
  exact sectionTyped (reindex c (.shift h.extend)) (t.wk h) v

def extension : HasType B Γ (extend c.proof.term)
    ((fiberAt P (root a)).arrow (.pi (coslice A a) P)) :=
  .lam (c.family.instantiate t.regular.ctx (rootTyped t)) (extendBody c t)

def extendBeta (v : HasType B Γ u (fiberAt P (root a))) :
    TmEq B Γ ((extend c.proof.term).app u) (sectionOf c.proof.term u) (.pi (coslice A a) P) := by
  have e := Derivation.piBeta v.regular.out (extendBody c t) v
  rw [Ty.drop_inst, section_sub, Tm.drop_inst] at e
  exact e

def evaluate (v : HasType B Γ u (fiberAt P (root a))) :
    Path B Γ (fiberAt P (root a))
      ((InitialObject.eval (root a)).app ((extend c.proof.term).app u)) u := by
  let z := rootTyped t
  let e := (InitialObject.evaluation c.family z).arrowCongr (extendBeta c t v)
  let h := e.trans ((InitialObject.evalBeta z (sectionTyped c t v)).trans (sectionBeta c t v (idEdge t)))
  exact h.toPath.concat ((c.congr (Connection.edge (idEdge t)) (idEdge z) (fixed t).toPath v).concat
    (c.unit z v))

def recoverSection (j : HasType B Γ g (.pi (coslice A a) P)) (w : WeakFunext B Γ) :
    Path B Γ (.pi (coslice A a) P) (sectionOf c.proof.term (g.app (root a))) g := by
  let z := rootTyped t
  let v := Derivation.app j z
  let h := sectionBody c t v
  refine Functions.ext w (sectionTyped c t v) j (Witness.changeEnds ?_ h.expandLam.sym (.refl j.expand))
  -- The section applied to the connection is itself a lift. Split the
  -- path motive only after identifying the endpoints over the generic pair.
  have k := j.replace (drop t)
  rw [Judgment.sub, Ty.sub, coslice_sub] at k
  have i := (reindex c (drop t)).sectionPath (Connection.edge (arrow t)) k
  rw [fiberAt, Ty.sub_comp, TSub.lift_one_arg] at i
  have b := c.family.splitBodyBeta (body c t v)
  let p := Derivation.pathF c.family h j.expand
  simp only [Tm.sub, root_sub] at b
  have q := i.changeEnds b.sym (.refl i.typed.regular.out.openPath.2.2)
  refine (p.splitBody (d := q.term) ?_).witness
  have hq := q.typed
  rw [Ty.sub]
  simp only [Tm.expand, Tm.sub, Tm.sub_comp, action_sub, Connection.lift_sub,
    root_sub] at hq ⊢
  exact hq

def restore (j : HasType B Γ g (.pi (coslice A a) P)) (w : WeakFunext B Γ) :
    Path B Γ (.pi (coslice A a) P)
      ((extend c.proof.term).app ((InitialObject.eval (root a)).app g)) g :=
  let z := rootTyped t
  let e := ((extension c t).arrowCongr (InitialObject.evalBeta z j)).trans (extendBeta c t (.app j z))
  e.toPath.concat (recoverSection c t j w)

def uncurriedInverse (w : WeakFunext B Γ) :
    Inverse B Γ (.pi (coslice A a) P) (fiberAt P (root a))
      (InitialObject.eval (root a)) (extend c.proof.term) := by
  let z := rootTyped t
  let i := Derivation.piF z.regular.out c.family
  let j := c.family.instantiate t.regular.ctx z
  have u := i.newest
  have v := j.newest
  rw [Ty.sub, coslice_sub] at u
  rw [Ty.inst_sub, root_sub] at v
  apply Functions.inverse w (InitialObject.evaluation c.family z) (extension c t)
  · rw [Tm.expand, extend_sub, InitialObject.eval_sub, Ty.sub, coslice_sub, root_sub]
    exact restore (reindex c (.shift i.extend)) (t.wk i) u (w.wk i)
  · rw [Tm.expand, extend_sub, InitialObject.eval_sub, fiberAt, Ty.inst_sub, root_sub]
    exact evaluate (reindex c (.shift j.extend)) (t.wk j) v

def dependentInverse (w : WeakFunext B Γ) :
    Inverse B Γ (A.curried (outgoing A a) P) (fiberAt P (root a))
      (dependentEval a) (.compose .curryMap (extend c.proof.term)) :=
  Functions.throughIso c.family.uncurryIso (uncurriedInverse c t w) w

/-- The chosen inverse computes by (9.9) judgmentally on an explicit pair. -/
def atArrow (v : HasType B Γ u (fiberAt P (root a))) (r : Edge B Γ A a x f) :
    TmEq B Γ ((((Tm.compose .curryMap (extend c.proof.term)).app u).app x).app f)
      (action c.proof.term (Connection.lift f) u) (fiberAt P (.pair x f)) := by
  let h := sectionTyped c t v
  let e := ((extension c t).composeAt c.family.curryMap v).trans
    ((c.family.curryMap.arrowCongr (extendBeta c t v)).trans h.curryBeta)
  have b : HasType B Γ f ((outgoing A a).sub (TSub.one x)) := by rw [outgoing_inst]; exact r.arrow
  exact (e.curriedAt r.tgt b).trans ((h.curryAt r.tgt b).trans (sectionBeta c t v r))

end Yoneda.Direct
end RSTT.Simplicial.Segal
