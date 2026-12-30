import SectionTransfer.OrdinaryIso
import SectionTransfer.Products

/-! RS 10.9 for ordinary products via the interpreted homotopy retract. -/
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
    (F : HasType B Γ f (A.arrow D))
include C U F

omit U in
theorem detectTotal (p : HasType B Γ u (Internal.based (A.arrow D) c f))
    (q : HasType B Γ v (Internal.based (A.arrow D) c f))
    (a : BasedMatch B Γ A D f u z) (b : BasedMatch B Γ A D f v z) :
    Real M B Γ (.path (Internal.based (A.arrow D) c f) u v) := by
  let X := F.regular.out.openPi.1
  let k := a.target.trans b.target.sym
  let e := (Derivation.piEta (.fst p)).trans
    ((Derivation.lamEq X k).trans (.sym (.piEta (.fst q))))
  let r := b.arrow.eqConv (homEq (.refl F.expand) k.sym)
  let t := Derivation.fst p
  exact totalJoin C F p q e (compDetect (isoArrow F t (basedIso p))
    (isoArrow F t (basedRetarget q e.sym)) (a.arrow.trans r.sym))

theorem retractTotal (w : HasType B Γ v (reflectsAll A D c d f)) (h : Witness B Γ (Internal.complete D d)) :
    Real M B Γ (Internal.based (A.arrow D) c f).isContr := by
  let X := F.regular.out.openPi.1
  let L := basedForm C F
  let R := pointBasedForm U F
  have p := L.newest
  have q := R.newest
  rw [based_sub,Ty.arrow_sub] at p
  rw [pointBased_sub] at q
  let i := presentBased (arrowSegal C L) (weakSegal U L) (F.wkArrow L) p
  have z := w.wk R
  rw [Judgment.sub,reflectsAll_sub] at z
  let j := collectTotalVia (arrowSegal C R) (F.wkArrow R) z q
  have I : HasType B (Γ.snoc (Internal.based (A.arrow D) c f)) i.1.term
      ((pointBased A D d f).sub TSub.shift) := by rw [pointBased_sub]; exact i.1.typed
  have J : HasType B (Γ.snoc (pointBased A D d f)) j.1.term
      ((Internal.based (A.arrow D) c f).sub TSub.shift) := by rw [based_sub,Ty.arrow_sub]; exact j.1.typed
  refine retractBody L R I J ?_ ?_
  · let t := (TypedSubst.shift L.extend).snoc I
    have b := j.2.sub (X.wk R) t
    have k := J.replace t
    simp only [Judgment.sub,Ty.sub_comp,Tm.sub_comp,TSub.shift_snoc] at b k
    rw [based_sub,Ty.arrow_sub] at k ⊢
    exact detectTotal (arrowSegal C L) (F.wkArrow L) k p b i.2
  · have e := h.wk X
    rw [complete_sub] at e
    let t := R.openPi.2
    exact useArrow (.piF X t.isContr) R.isContr (weak t) (ofTerm (applyComplete e F.expand).lam.typed)

theorem contractTotal (h : Witness B Γ (Internal.complete D d)) :
    Real M B Γ (Internal.based (A.arrow D) c f).isContr := by
  let t := reflectsAllForm C U F
  refine discharge (basedForm C F).isContr t (recoverAll C U F) ?_
  have v := t.newest
  have k := h.wk t
  rw [reflectsAll_sub] at v
  rw [complete_sub] at k
  rw [Ty.isContr_sub,based_sub,Ty.arrow_sub]
  exact retractTotal (arrowSegal C t) (weakSegal U t) (F.wkArrow t) v k

omit F in
theorem exponentComplete (h : Witness B Γ (Internal.complete D d)) :
    Real M B Γ (Internal.complete (A.arrow D) c) := by
  let t := C.regular.out.openPi.1
  have v := t.newest
  have k := h.wk t
  rw [Ty.arrow_sub] at v
  rw [complete_sub] at k
  refine abstractPi t ?_
  rw [Ty.arrow_sub]
  exact contractTotal (arrowSegal C t) (weakSegal U t) v k

end

theorem exponentOfTerm (X : IsType B Γ A) (r : Witness B Γ (rezk D)) :
    Real M B Γ (rezk (A.arrow D)) := by
  let U := Derivation.fst r.typed
  let h := X.arr U.regular.out.openPi.1
  let t := segalForm h
  refine discharge (rezkForm h) t (ordinarySegal X U) ?_
  have s := t.newest
  have e := Derivation.snd r.typed
  rw [complete_sub,Ty.drop_inst] at e
  have k := e.witness.wk t
  rw [complete_sub] at k
  rw [isSegal_sub,Ty.arrow_sub] at s
  rw [rezk_sub,Ty.arrow_sub]
  exact asRezk s (exponentComplete s (weakSegal U t) k)

/-- RS 10.9, transferred with all extensionality instances discharged. -/
theorem theorem109 (X : IsType B Γ A) (Y : IsType B Γ D) (r : Real M B Γ (rezk D)) :
    Real M B Γ (rezk (A.arrow D)) := by
  let t := rezkForm Y
  refine discharge (rezkForm (X.arr Y)) t r ?_
  have v := t.newest
  rw [rezk_sub] at v
  rw [rezk_sub,Ty.arrow_sub]
  exact exponentOfTerm (X.wk t) v.witness

end
end RSTT.Simplicial.Split.External.Real
