import YonedaTransfer.Local

/-! The proof of Functions.ext needs only the weak instance for the
family of based path spaces at f. Expose that single premise so it can
be realized in an arbitrary legal environment. -/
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

def needed (A : Ty sig n m) (P : Ty sig n (m+1)) (f : Tm sig n m) :=
  A.weakFunext (.sigma P (P.fromPoint f.expand))

theorem needed_sub {l} (σ : TSub sig n m l) :
    (needed A P f).sub σ = needed (A.sub σ) (P.sub σ.lift) (f.sub σ) := by
  simp only [needed, Ty.weakFunext, Ty.arrow_sub, Ty.isContr_sub, Ty.sub,
    Ty.fromPoint_sub, Tm.expand_sub]

def localExt (w : Witness B Γ (needed A P f)) (s : HasType B Γ f (.pi A P)) (t : HasType B Γ g (.pi A P))
    (e : Ordinary.Path B (Γ.snoc A) P f.expand g.expand) :
    Ordinary.Path B Γ (.pi A P) f g := by
  let a := s.regular.out.openPi.1
  let b := s.expand
  let X := b.fromPoint
  let C := Derivation.sigmaF b.regular.out X
  let Z := Derivation.piF a C
  let c : Contr B (Γ.snoc A) (.sigma P (P.fromPoint f.expand)) := PathEnd.left.contractible b
  let U := Witness.contractPi (P := .sigma P (P.fromPoint f.expand)) w c
  have i : HasType B (Γ.snoc A) (.refl f.expand) ((P.fromPoint f.expand).sub (TSub.one f.expand)) := by
    rw [Ty.fromPoint_inst]
    exact .introId b
  have j : HasType B (Γ.snoc A) e.term ((P.fromPoint f.expand).sub (TSub.one g.expand)) := by
    rw [Ty.fromPoint_inst]
    exact e.typed
  let k := Derivation.pair b.regular.out X b i
  let l := Derivation.pair b.regular.out X t.expand j
  let q := U.join (.lam a k) (.lam a l)
  have z := Z.newest
  rw [Ty.sub, Ty.sub] at z
  have u := q.onBody (D := .pi A P) (d := .lam (.fst (Tm.var 0).expand)) (by
    rw [Ty.sub]
    exact .lam (a.wk Z) (.fst z.expand))
  simp only [Tm.sub, Tm.expand_sub] at u
  let left := (.trans (Derivation.fstEq k.expandLam) (Derivation.fstBeta b.regular.out X b i) :
    TmEq _ _ _ _ _)
  let right := (.trans (Derivation.fstEq l.expandLam) (Derivation.fstBeta b.regular.out X t.expand j) :
    TmEq _ _ _ _ _)
  exact u.changeEnds ((Derivation.lamEq a left).trans (.sym (.piEta s)))
    ((Derivation.lamEq a right).trans (.sym (.piEta t)))


def points (A : Ty sig n m) (P : Ty sig n (m+1)) (f g : Tm sig n m) :=
  Ty.pi A (.path P f.expand g.expand)

theorem points_sub {l} (σ : TSub sig n m l) :
    (points A P f g).sub σ = points (A.sub σ) (P.sub σ.lift) (f.sub σ) (g.sub σ) := by
  simp only [points, Ty.sub,Tm.expand_sub]

theorem ext (s : HasType B Γ f (.pi A P)) (t : HasType B Γ g (.pi A P))
    (e : Real M B (Γ.snoc A) (.path P f.expand g.expand)) :
    Real M B Γ (.path (.pi A P) f g) := by
  let d := s.regular.out
  let a := d.openPi.1
  let c := Derivation.sigmaF s.expand.regular.out s.expand.fromPoint
  let h : IsType B Γ (needed A P f) := c.weakFunext
  let k : IsType B Γ (points A P f g) := .piF a (.pathF d.openPi.2 s.expand t.expand)
  refine two (.pathF d s t) h k (weak c) (abstractPi a e) ?_
  let z := k.wk h
  have w := h.newest.wk z
  let Δ := (Γ.snoc (needed A P f)).snoc ((points A P f g).sub TSub.shift)
  have q : HasType B Δ (.var 0) (((points A P f g).sub TSub.shift).sub TSub.shift) := z.newest
  have r := (s.wk h).wk z
  have u := (t.wk h).wk z
  simp only [Judgment.sub,needed_sub] at w
  simp only [points_sub] at q
  simp only [Judgment.sub,Ty.sub] at r u ⊢
  exact localExt w.witness r u ⟨_,q.expand⟩

end Real

end
end RSTT.Simplicial.Split.External
