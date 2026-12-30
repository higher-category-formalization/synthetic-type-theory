import YonedaTransfer

/-! The direct proof of 9.5 for a family on the coslice.
Products and based path contractions are discharged as in 9.1. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H K : Ty sig n m} {P : Ty sig n (m+1)} {f g x y : Tm sig n m}

namespace Dependent
open Segal.Yoneda Segal.Yoneda.Direct

theorem compose {E : Ty sig n m} (s : HasType B Γ f (A.arrow D))
    (t : HasType B Γ g (D.arrow E)) (d : IsType B Γ E)
    (i : Real M B Γ (A.isEquiv D f)) (j : Real M B Γ (D.isEquiv E g)) :
    Real M B Γ (A.isEquiv E (.compose g f)) := by
  let h := s.isEquiv t.regular.out.openPi.1
  let k := t.isEquiv d
  refine Real.two ((s.composeArrow t).isEquiv d) h k i j ?_
  let z := k.wk h
  let Δ := (Γ.snoc (A.isEquiv D f)).snoc ((D.isEquiv E g).sub TSub.shift)
  have l : HasType B Δ (.var 1) (((A.isEquiv D f).sub TSub.shift).sub TSub.shift) := h.newest.wk z
  have r : HasType B Δ (.var 0) (((D.isEquiv E g).sub TSub.shift).sub TSub.shift) := z.newest
  change Witness B Δ (((A.isEquiv E (.compose g f)).sub TSub.shift).sub TSub.shift)
  simp only [Ty.isEquiv_sub,Tm.compose_sub] at l r ⊢
  exact ComposeFiber.composeEquiv ((s.wkArrow h).wkArrow z) ((t.wkArrow h).wkArrow z) l r

variable (M : Open.Model.{u} L) {a : Tm sig n m}
  (c : Segal.Covariant B Γ (coslice A a) P) (t : HasType B Γ a A)
include t

theorem recover (j : HasType B Γ g (.pi (coslice A a) P)) :
    Real M B Γ (.path (.pi (coslice A a) P) (sectionOf c.proof.term (g.app (root a))) g) := by
  let z := rootTyped t
  let v := Derivation.app j z
  let h := Direct.sectionBody c t v
  refine Real.ext (Direct.sectionTyped c t v) j
    (Real.ends ?_ h.expandLam.sym (.refl j.expand))
  have k := j.replace (Direct.drop t)
  rw [Judgment.sub, Ty.sub, coslice_sub] at k
  have i := (Direct.reindex c (Direct.drop t)).sectionPath (Connection.edge (Direct.arrow t)) k
  rw [fiberAt, Ty.sub_comp, TSub.lift_one_arg] at i
  have b := c.family.splitBodyBeta (Direct.body c t v)
  let p := Derivation.pathF c.family h j.expand
  simp only [Tm.sub, root_sub] at b
  have q := i.changeEnds b.sym (.refl i.typed.regular.out.openPath.2.2)
  refine Real.ofTerm (p.splitBody (d := q.term) ?_)
  have hq := q.typed
  rw [Ty.sub]
  simp only [Tm.expand, Tm.sub, Tm.sub_comp, action_sub, Connection.lift_sub, root_sub] at hq ⊢
  exact hq

theorem restore (j : HasType B Γ g (.pi (coslice A a) P)) :
    Real M B Γ (.path (.pi (coslice A a) P)
      ((Direct.extend c.proof.term).app ((InitialObject.eval (root a)).app g)) g) :=
  let z := rootTyped t
  let e := ((Direct.extension c t).arrowCongr (InitialObject.evalBeta z j)).trans
    (Direct.extendBeta c t (.app j z))
  Real.ends (recover M c t j) e.sym (.refl j)

theorem uncurried :
    Real M B Γ ((Ty.pi (coslice A a) P).isEquiv (fiberAt P (root a)) (InitialObject.eval (root a))) ∧
    Real M B Γ ((fiberAt P (root a)).isEquiv (.pi (coslice A a) P) (Direct.extend c.proof.term)) := by
  let z := rootTyped t
  let i := Derivation.piF z.regular.out c.family
  let j := c.family.instantiate t.regular.ctx z
  let s := InitialObject.evaluation c.family z
  let r := Direct.extension c t
  have u := i.newest
  have v := j.newest
  rw [Ty.sub, coslice_sub] at u
  rw [Ty.inst_sub, root_sub] at v
  have l : Real M B Γ (Real.law (.pi (coslice A a) P) (InitialObject.eval (root a))
      (Direct.extend c.proof.term)) := by
    apply Real.compose s r
    rw [Tm.expand, extend_sub, InitialObject.eval_sub, Ty.sub, coslice_sub, root_sub]
    exact restore M (Direct.reindex c (.shift i.extend)) (t.wk i) u
  have q : Real M B Γ (Real.law (fiberAt P (root a)) (Direct.extend c.proof.term)
      (InitialObject.eval (root a))) := by
    apply Real.compose r s
    rw [Tm.expand, extend_sub, InitialObject.eval_sub, fiberAt, Ty.inst_sub, root_sub]
    exact Real.ofTerm (Direct.evaluate (Direct.reindex c (.shift j.extend)) (t.wk j) v).typed
  exact ⟨Real.equivalence s r l q,Real.equivalence r s q l⟩

include c in
theorem theorem95 :
    Real M B Γ ((A.curried (outgoing A a) P).isEquiv (fiberAt P (root a)) (dependentEval a)) :=
  compose c.family.uncurryIso.forward (InitialObject.evaluation c.family (rootTyped t))
    (c.family.instantiate t.regular.ctx (rootTyped t)) (Real.ofTerm c.family.uncurryIso.isEquiv.typed)
    (uncurried M c t).1

end Dependent

end
end RSTT.Simplicial.Split.External
