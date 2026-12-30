import SectionTransfer.OrdinaryBi

/-! RS 10.4 for ordinary exponents, including the arrow equation in both directions. -/
namespace RSTT.Simplicial.Split.External.Real
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison Internal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m l : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

section
variable (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
include C U F G

theorem viaMatch (w : HasType B Γ h (reflects A D c d f g))
    (i : HasType B Γ a ((isos (A.arrow D) c f g).arrow (pointIso A D d f g)))
    (b : Match B (Γ.snoc (isos (A.arrow D) c f g)) (A.sub TSub.shift) (D.sub TSub.shift)
      (f.sub TSub.shift) (g.sub TSub.shift) (.var 0) a.expand) :
    Real M B Γ ((isos (A.arrow D) c f g).isEquiv (pointIso A D d f g) a) := by
  let j := takeVia C U F G w
  let L := isosForm C F G
  let R := pointIsoForm U F G
  let X := F.regular.out.openPi.1
  refine equivalence i j.1.typed (compose i j.1.typed ?_) (compose j.1.typed i ?_)
  · have k := matchApply R j.2 X L i.expand
    rw [expand_snoc] at k
    have p := (j.1.typed.wkArrow L).applyArrow i.expand
    have q := L.newest
    rw [isos_sub,Ty.arrow_sub] at p q ⊢
    let l := F.wkArrow L
    let r := G.wkArrow L
    exact isoJoin (arrowSegal C L) l r p q
      (compDetect (isoArrow l r p) (isoArrow l r q) (k.trans b.sym))
  · have k := matchApply L b X R j.1.typed.expand
    rw [expand_snoc] at k
    have p := (i.wkArrow R).applyArrow j.1.typed.expand
    have q := R.newest
    rw [pointIso_sub] at p q ⊢
    let x := X.wk R
    exact ext p q (isoJoin (weakSegal (weakSegal U R) x)
      (F.wkArrow R).expand (G.wkArrow R).expand p.expand q.expand (k.sym.trans j.2))

/-- The section asserts equivalence of the particular map computing components. -/
theorem theorem104 :
    Real M B Γ ((isos (A.arrow D) c f g).isEquiv (pointIso A D d f g) (giveIso C U F G).1.term) := by
  let t := reflectsForm C U F G
  let L := isosForm C F G
  let R := pointIsoForm U F G
  let i := giveIso C U F G
  let s := i.1.typed
  refine discharge (s.isEquiv R) t (recoverEdges C U F G) ?_
  have w := t.newest
  rw [reflects_sub] at w
  have j := s.wkArrow t
  let σ := TypedSubst.shift t.extend
  let p := L.wk t
  let k := σ.lift p.extend (.tyRefl p)
  let X := F.regular.out.openPi.1
  have b := matchSub (X.wk L) i.2 k
  simp only [Ty.shift_sub,Tm.shift_sub,Tm.expand_sub] at b
  rw [Ty.isEquiv_sub]
  simp only [isos_sub,Ty.arrow_sub,pointIso_sub] at b j ⊢
  exact viaMatch (arrowSegal C t) (weakSegal U t) (F.wkArrow t) (G.wkArrow t) w j b

end

end
end RSTT.Simplicial.Split.External.Real
