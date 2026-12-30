import YonedaTransfer.Inverse

/-! The Segal proof uses naturality for the representable. The direct
proof works over a general base. They have the same evaluation and inverse. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Open Segal

noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H K : Ty sig n m} {P : Ty sig n (m+1)} {f g x y : Tm sig n m}

namespace Proof
open Segal.Yoneda Segal.InitialFiber
variable {a : Tm sig n m} (M : Open.Model.{u} L) (c : Segal.Covariant B Γ A P)
  (t : HasType B Γ a A) (S : Option (Witness B Γ (isSegal A)))

def component (j : HasType B Γ g (maps A a P)) (r : Edge B Γ A a x f) :
    Ordinary.Path B Γ (fiberAt P x) (action c.proof.term f (atId a g)) ((g.app x).app f) :=
  match S with
  | none => Direct.component c t j r
  | some s => componentPath c t s j r

include t S in
theorem onObject (j : HasType B Γ g (maps A a P)) (s : HasType B Γ x A) :
    Real M B Γ (.path ((hom A a x).arrow (fiberAt P x)) (transportMap c.proof.term (atId a g)) (g.app x)) := by
  let h := homForm t s
  let u := Segal.Yoneda.value t j
  have q := component (c.wk h) (t.wk h) (S.map (fun z => wkSegal z h)) (weakenMap j h) (generic t s)
  rw [← atId_sub, fiberAt, ← Ty.inst_sub] at q
  apply Real.ext (actionTyped c t u s) (mapAt j s)
  exact Real.ofTerm (q.changeEnds (actionBeta c t u s).sym (.refl (mapAt j s).expand)).typed

include t S in
theorem recoverAll (j : HasType B Γ g (maps A a P)) :
    Real M B Γ (.path (maps A a P) ((yon c.proof.term).app ((evid a).app g)) g) := by
  let d := t.regular.out
  have k := onObject M (c.wk d) (t.wk d) (S.map (fun z => wkSegal z d)) (weakenMap j d) d.newest
  rw [fiberAt, Ty.reopen, ← atId_sub] at k
  let z := Segal.Yoneda.value t j
  have e := ((yonTyped c t).arrowCongr (evalBeta c.family t j)).trans (yonBeta c t z)
  exact Real.ends (Real.ext (sendTyped c t z) j
    (Real.ends k (sendBody c t z).expandLam.sym (.refl j.expand))) e.sym (.refl j)

include t S in
theorem laws :
    Real M B Γ (Real.law (maps A a P) (evid a) (yon c.proof.term)) ∧
    Real M B Γ (Real.law (fiberAt P a) (yon c.proof.term) (evid a)) := by
  let i := form c.family t
  let j := c.family.instantiate t.regular.ctx t
  have u := i.newest
  have v := j.newest
  rw [maps_sub] at u
  rw [Ty.inst_sub] at v
  constructor
  · apply Real.compose (evaluation c.family t) (yonTyped c t)
    rw [Tm.expand, yon_sub, evid_sub, maps_sub]
    exact recoverAll M (c.wk i) (t.wk i) (S.map (fun z => wkSegal z i)) u
  · apply Real.compose (yonTyped c t) (evaluation c.family t)
    rw [Tm.expand, yon_sub, evid_sub, fiberAt, Ty.inst_sub]
    exact Real.ofTerm (Segal.Yoneda.compute (c.wk j) (t.wk j) v).typed

include t S in
theorem both :
    Real M B Γ ((maps A a P).isEquiv (fiberAt P a) (evid a)) ∧
    Real M B Γ ((fiberAt P a).isEquiv (maps A a P) (yon c.proof.term)) :=
  let s := evaluation c.family t
  let z := yonTyped c t
  let r := laws M c t S
  ⟨Real.equivalence s z r.1 r.2,Real.equivalence z s r.2 r.1⟩

end Proof

end
end RSTT.Simplicial.Split.External
