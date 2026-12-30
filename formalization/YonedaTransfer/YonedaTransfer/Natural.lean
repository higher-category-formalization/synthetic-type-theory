import YonedaTransfer.Yoneda

/-! RS 9.2 at the two strengths of equality in the original proof. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H K : Ty sig n m} {P : Ty sig n (m+1)} {f g x y : Tm sig n m}

namespace Natural
open Segal.Yoneda Segal.Yoneda.Target Segal.InitialFiber
variable (M : Open.Model.{u} L) {Q : Ty sig n (m+1)} {a h u : Tm sig n m}
  (c : Segal.Covariant B Γ A P) (d : Segal.Covariant B Γ A Q)
  (k : HasType B Γ h (fiberMap A P Q)) (t : HasType B Γ a A)
  (v : HasType B Γ u (fiberAt P a))
include c d k t v

theorem atObject (s : HasType B Γ x A) :
    Real M B Γ (.path ((hom A a x).arrow (fiberAt Q x))
      ((pasted h (send c.proof.term u)).app x)
      ((send d.proof.term ((h.app a).app u)).app x)) := by
  let i := homForm t s
  let lhs := mapAt (pastedTyped k (sendTyped c t v)) s
  let rhs := mapAt (sendTyped d t ((fiberComponent k t).applyArrow v)) s
  apply Real.ext lhs rhs
  simp only [Tm.expand, Tm.sub, pasted_sub, send_sub, fiberAt, Ty.inst_sub]
  exact Real.ofTerm (onEdge (c.wk i) (d.wk i) (wkMap k i) (t.wk i) (wkVal v i) (generic t s)).typed

theorem atValue :
    Real M B Γ (.path (maps A a Q) (pasted h (send c.proof.term u))
      (send d.proof.term ((h.app a).app u))) := by
  let i := t.regular.out
  let lhs := pastedTyped k (sendTyped c t v)
  let rhs := sendTyped d t ((fiberComponent k t).applyArrow v)
  have p := atObject M (c.wk i) (d.wk i) (wkMap k i) (t.wk i)
    (wkVal v i) i.newest
  rw [fiberAt, Ty.reopen] at p
  apply Real.ext lhs rhs
  simp only [Tm.expand, pasted_sub, send_sub, Tm.sub]
  exact p

theorem forYon :
    Real M B Γ (.path (maps A a Q) ((Target.post h).app ((yon c.proof.term).app u))
      ((yon d.proof.term).app ((h.app a).app u))) :=
  let lhs := ((postTyped k t).arrowCongr (yonBeta c t v)).trans
    (postBeta k t (sendTyped c t v))
  let rhs := yonBeta d t ((fiberComponent k t).applyArrow v)
  Real.ends (atValue M c d k t v) lhs.sym rhs.sym

omit v in
/-- The second equality of RS 9.2, in the internal identity type. -/
theorem inverseSquare :
    Real M B Γ (.path ((fiberAt P a).arrow (maps A a Q))
      (.compose (Target.post h) (yon c.proof.term)) (.compose (yon d.proof.term) (h.app a))) := by
  let i := c.family.instantiate t.regular.ctx t
  let F := yonTyped c t
  let G := postTyped k t
  let H := fiberComponent k t
  let K := yonTyped d t
  let l := ((G.wkArrow i).applyArrow F.expand).expandLam
  let r := ((K.wkArrow i).applyArrow H.expand).expandLam
  have b := i.newest
  rw [Ty.inst_sub] at b
  have p := forYon M (c.wk i) (d.wk i) (wkMap k i) (t.wk i) b
  apply Real.ext (F.composeArrow G) (H.composeArrow K)
  refine Real.ends ?_ l.sym r.sym
  simp only [Tm.expand, Tm.sub, yon_sub, Target.post_sub, maps_sub]
  exact p


omit c v in
theorem evaluationSquareAt :
    Open.ValidAt (@M.table) B Γ (.eq (.compose (h.app a) (evid a)) (.compose (evid a) (Target.post h))
      ((maps A a P).arrow (fiberAt Q a))) :=
  (M.result (evaluationSquare k t d.family)).2

end Natural

end
end RSTT.Simplicial.Split.External
