import Foundation.RSTT.Identity

/-! The converse to the contractible total space criterion for based induction. -/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)}
  {x y u v p f : Tm S n m}

namespace Total

def pairPath (h : IsType B (Γ.snoc A) P) (e : HasType B Γ p (.path A x y))
    (a : HasType B Γ u (P.sub (TSub.one x))) :
    Path B Γ (.sigma A P) (.pair x u) (.pair y (.transport A P x y p u)) := by
  let t := e.regular.out.openPath.2.1
  let b := h.regular.ctx.openCtx.2
  let z := Derivation.pair b h t a
  let k := t.genericPath
  have d : HasType _ _ ((Tm.pair x u).sub TSub.dropTwo)
      ((Ty.sigma A P).sub TSub.dropTwo) :=
    z.replace (.comp (.shift b.extend) (.shift t.fromPoint.extend))
  have q : HasType _ _ (u.sub TSub.dropTwo)
      ((P.sub (TSub.one x)).sub TSub.dropTwo) :=
    a.replace (.comp (.shift b.extend) (.shift t.fromPoint.extend))
  rw [Ty.sub, Tm.sub] at d
  rw [Ty.inst_sub] at q
  let r := d.regular.out.openSigma
  let w := Derivation.pair r.1 r.2 k.regular.out.openPath.2.2 (r.2.transport k q)
  let M := Derivation.pathF d.regular.out d w
  have law (c d : Tm S n m) : TSub.comp TSub.dropTwo (TSub.two c d) = Tm.var := rfl
  have H := Witness.inductPath M (by
    simp only [Ty.sub, Tm.sub, Tm.transport_sub, Tm.drop_two, Ty.sub_comp,
      TSub.lift_comp, law, TSub.lift_id, Ty.sub_id]
    exact ((h.pairCongr (.refl t) (h.transportBeta t a)).sym).toPath) e
  simp only [Ty.sub, Tm.sub, Tm.transport_sub, Tm.drop_two, Ty.sub_comp,
      TSub.lift_comp, law, TSub.lift_id, Ty.sub_id] at H
  exact H

def fixedPair (h : IsType B (Γ.snoc A) P) (a : HasType B Γ x A)
    (e : Path B Γ (P.sub (TSub.one x)) u v) :
    Path B Γ (.sigma A P) (.pair x u) (.pair x v) := by
  let b := e.typed.regular.out.openPath.1
  have t := (Derivation.sigmaF a.regular.out h).wk b
  rw [Judgment.sub, Ty.sub] at t
  let r := t.openSigma
  have k := e.onBody (D := .sigma A P) (d := .pair (x.sub TSub.shift) (.var 0))
    (.pair r.1 r.2 (a.wk b) (by rw [← Ty.inst_sub]; exact b.newest))
  simp only [Tm.sub, Tm.drop_inst] at k
  exact k

def basedLine (h : IsType B (Γ.snoc A) P) (_a : HasType B Γ x A)
    (z : HasType B Γ u (P.sub (TSub.one x))) (b : HasType B Γ y A)
    (w : HasType B Γ v (P.sub (TSub.one y)))
    (e : Witness B Γ ((Ty.path A x y).isEquiv (P.sub (TSub.one y)) (.pathMap A x P u y))) :
    Path B Γ (.sigma A P) (.pair x u) (.pair y v) :=
  let r := e.preimage w
  (pairPath h r.1.typed z).concat (fixedPair h b r.2)

/-- The argument only uses the map at the first projection of the generic pair. -/
def basedContr (h : IsType B (Γ.snoc A) P) (a : HasType B Γ x A)
    (z : HasType B Γ u (P.sub (TSub.one x)))
    (e : ∀ {l} {Δ : Ctx S n l} {σ : TSub S n m l} {b : Tm S n l},
      TypedSubst B Γ Δ σ → HasType B Δ b (A.sub σ) →
      Witness B Δ ((Ty.path (A.sub σ) (x.sub σ) b).isEquiv
        ((P.sub (TSub.lift σ)).sub (TSub.one b))
        (.pathMap (A.sub σ) (x.sub σ) (P.sub (TSub.lift σ)) (u.sub σ) b))) :
    Contr B Γ (.sigma A P) := by
  let t := Derivation.sigmaF a.regular.out h
  refine contract (.pair a.regular.out h a z) ?_
  have q := t.newest
  rw [Ty.sub] at q
  have r := z.wk t
  rw [Judgment.sub, Ty.inst_sub] at r
  let y := Derivation.fst q
  let k := basedLine q.regular.out.openSigma.2 (a.wk t) r y (.snd q)
    (e (.shift t.extend) y)
  exact k.concat (Derivation.sigmaEta q).sym.toPath

end Total
end RSTT.Ordinary
