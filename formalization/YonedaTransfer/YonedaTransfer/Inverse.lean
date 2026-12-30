import YonedaTransfer.Ext

/-! Transfer pointwise inverse laws to the internal type of equivalences. -/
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

namespace Real
theorem ends {x' y' : Tm sig n m} (p : Real M B Γ (.path A x y))
    (i : TmEq B Γ x x' A) (j : TmEq B Γ y y' A) : Real M B Γ (.path A x' y') := by
  intro W e l
  let d := Derivation.pathEq (.tyRefl i.regular.out.1) i j
  obtain ⟨T,a,b⟩ := (M.result d).2 l
  exact ⟨T,b,atName p d.regular.out.1 l a⟩

def law (A : Ty sig n m) (f g : Tm sig n m) :=
  Ty.path (A.arrow A) (.compose g f) .identity

theorem law_sub {l} (σ : TSub sig n m l) :
    (law A f g).sub σ = law (A.sub σ) (f.sub σ) (g.sub σ) := by
  rw [law,Ty.sub,Ty.arrow_sub,Tm.compose_sub]
  rfl

theorem compose (s : HasType B Γ f (A.arrow D)) (t : HasType B Γ g (D.arrow A))
    (e : Real M B (Γ.snoc A) (.path (A.sub TSub.shift) ((g.sub TSub.shift).app f.expand) (.var 0))) :
    Real M B Γ (law A f g) := by
  let a := s.regular.out.openPi.1
  let r := (t.wkArrow a).applyArrow s.expand
  exact ext (s.composeArrow t) (.lam a a.newest)
    (ends e r.expandLam.sym a.newest.expandLam.sym)

def lawForm (s : HasType B Γ f (A.arrow D)) (t : HasType B Γ g (D.arrow A)) :
    IsType B Γ (law A f g) :=
  let a := s.regular.out.openPi.1
  .pathF (a.arr a) (s.composeArrow t) (.lam a a.newest)

theorem equivalence (s : HasType B Γ f (A.arrow D)) (t : HasType B Γ g (D.arrow A))
    (i : Real M B Γ (law A f g)) (j : Real M B Γ (law D g f)) :
    Real M B Γ (A.isEquiv D f) := by
  let h := lawForm s t
  let k := lawForm t s
  refine two (s.isEquiv t.regular.out.openPi.1) h k i j ?_
  let z := k.wk h
  let Δ := (Γ.snoc (law A f g)).snoc ((law D g f).sub TSub.shift)
  have l : HasType B Δ (.var 1) (((law A f g).sub TSub.shift).sub TSub.shift) := h.newest.wk z
  have r : HasType B Δ (.var 0) (((law D g f).sub TSub.shift).sub TSub.shift) := z.newest
  simp only [law_sub] at l r
  simp only [Ty.isEquiv_sub]
  exact Ordinary.Inverse.equiv ⟨(s.wkArrow h).wkArrow z,(t.wkArrow h).wkArrow z,⟨_,l⟩,⟨_,r⟩⟩

end Real

end
end RSTT.Simplicial.Split.External
