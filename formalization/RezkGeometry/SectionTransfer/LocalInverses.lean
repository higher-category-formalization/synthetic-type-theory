import SectionTransfer.LocalPaths

/-! Realize common inverses and the proposition comparison from local sections. -/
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

theorem commonWitness (C : HasType B Γ c (isSegal A))
    (F : Edge B Γ A f g a) (G : Edge B Γ A g f b)
    (p : Real M B Γ (.path (hom A f f) (comp c f g f a b) (identity f)))
    (q : Real M B Γ (.path (hom A g g) (comp c g f g b a) (identity g))) :
    Real M B Γ (bi A c f g a) := by
  let X := Derivation.pathF (homForm F.src F.src) (composeEdge C F G).arrow (idEdge F.src).arrow
  let Y := Derivation.pathF (homForm F.tgt F.tgt) (composeEdge C G F).arrow (idEdge F.tgt).arrow
  refine two (biForm C F) X Y p q ?_
  let z := Y.wk X
  have u := X.newest.wk z
  have v := z.newest
  let Δ := (Γ.snoc (.path (hom A f f) (comp c f g f a b) (identity f))).snoc
    ((Ty.path (hom A g g) (comp c g f g b a) (identity g)).sub TSub.shift)
  change Derivation _ Δ _ at u v
  simp only [Judgment.sub,Ty.sub,hom_sub,comp_sub,identity_sub] at u v
  simp only [bi_sub]
  exact Common.witness ⟨weakSegal (weakSegal C X) z,(F.wk X).wk z,(G.wk X).wk z,u.witness,v.witness⟩

theorem general103 (s : HasType B Γ f (A.arrow D))
    (a : IsType B Γ A) (d : IsType B Γ D)
    (r : Real M B Γ (D.arrow A))
    (p : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {x : Tm sig n l},
      TypedSubst B Γ Δ σ → HasType B Δ x (A.sub σ) → Real M B Δ (A.sub σ).isContr)
    (q : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {x : Tm sig n l},
      TypedSubst B Γ Δ σ → HasType B Δ x (D.sub σ) → Real M B Δ (D.sub σ).isContr) :
    Real M B Γ (A.isEquiv D f) := by
  let t := d.arr a
  have j := t.newest
  rw [Ty.arrow_sub] at j
  let i := s.wkArrow t
  refine discharge (s.isEquiv d) t r ?_
  rw [Ty.isEquiv_sub]
  refine equivalence i j (compose i j ?_) (compose j i ?_)
  · let y := a.wk t
    have k := (TypedSubst.shift t.extend).comp (.shift y.extend)
    have z := y.newest
    rw [Ty.sub_comp] at z
    have h := p k z
    rw [← Ty.sub_comp] at h
    exact connect ((j.wkArrow y).applyArrow i.expand) y.newest h
  · let y := d.wk t
    have k := (TypedSubst.shift t.extend).comp (.shift y.extend)
    have z := y.newest
    rw [Ty.sub_comp] at z
    have h := q k z
    rw [← Ty.sub_comp] at h
    exact connect ((i.wkArrow y).applyArrow j.expand) y.newest h

end
end RSTT.Simplicial.Split.External.Real
