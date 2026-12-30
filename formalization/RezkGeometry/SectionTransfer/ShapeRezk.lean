import SectionTransfer.ShapeIso
import SectionTransfer.Products

/-! RS 10.9 over a shape via the interpreted homotopy retract. -/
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

namespace Shapes

open Internal.Shapes

section
variable (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D))
include C U F

omit U in
theorem detectTotal (p : HasType B Γ u (Internal.based (.diagram K D) c f))
    (q : HasType B Γ v (Internal.based (.diagram K D) c f))
    (a : BasedMatch B Γ K D f u z) (b : BasedMatch B Γ K D f v z) :
    Real M B Γ (.path (Internal.based (.diagram K D) c f) u v) := by
  let k := a.target.trans b.target.sym
  let e := F.regular.out.openExt.equal (.fst p) (.fst q) k
  let r := b.arrow.eqConv (homEq (.refl F.openSection) k.sym)
  let t := Derivation.fst p
  exact totalJoin C F p q e (compDetect (isoArrow F t (basedIso p))
    (isoArrow F t (basedRetarget q e.sym)) (a.arrow.trans r.sym))

theorem retractTotal (w : HasType B Γ v (reflectsAll K D c d f)) (h : Witness B Γ (Internal.complete D d)) :
    Real M B Γ (Internal.based (.diagram K D) c f).isContr := by
  let L := basedForm C F
  let R := pointBasedForm U F
  have p := L.newest
  have q := R.newest
  rw [based_sub,Ty.diagram_sub] at p
  rw [Internal.Shapes.pointBased_sub] at q
  let i := presentBased (diagramSegal C L) (weakSegal U L) (wkDiagram F L) p
  have z := w.wk R
  rw [Judgment.sub,Internal.Shapes.reflectsAll_sub] at z
  let j := collectTotalVia (diagramSegal C R) (wkDiagram F R) z q
  have I : HasType B (Γ.snoc (Internal.based (.diagram K D) c f)) i.1.term
      ((pointBased K D d f).sub TSub.shift) := by rw [Internal.Shapes.pointBased_sub]; exact i.1.typed
  have J : HasType B (Γ.snoc (pointBased K D d f)) j.1.term
      ((Internal.based (.diagram K D) c f).sub TSub.shift) := by rw [based_sub,Ty.diagram_sub]; exact j.1.typed
  refine retractBody L R I J ?_ ?_
  · let t := (TypedSubst.shift L.extend).snoc I
    have b := j.2.sub t
    have k := J.replace t
    simp only [Judgment.sub,Ty.sub_comp,Tm.sub_comp,TSub.shift_snoc] at b k
    rw [based_sub,Ty.diagram_sub] at k ⊢
    exact detectTotal (diagramSegal C L) (wkDiagram F L) k p b i.2
  · have e := h.typed.rebase (.enter F.regular.ctx.wf K)
    rw [Judgment.ps,complete_ps] at e
    exact extensionContr R.openExt (applyComplete e.witness F.openSection)

theorem contractTotal (h : Witness B Γ (Internal.complete D d)) :
    Real M B Γ (Internal.based (.diagram K D) c f).isContr := by
  let t := reflectsAllForm C U F
  refine discharge (basedForm C F).isContr t (recoverAll C U F) ?_
  have v := t.newest
  have k := h.wk t
  rw [Internal.Shapes.reflectsAll_sub] at v
  rw [complete_sub] at k
  rw [Ty.isContr_sub,based_sub,Ty.diagram_sub]
  exact retractTotal (diagramSegal C t) (weakSegal U t) (wkDiagram F t) v k

omit F in
theorem exponentComplete (h : Witness B Γ (Internal.complete D d)) :
    Real M B Γ (Internal.complete (.diagram K D) c) := by
  let t := C.regular.out.openPi.1
  have v := t.newest
  have k := h.wk t
  rw [Ty.diagram_sub] at v
  rw [complete_sub] at k
  refine abstractPi t ?_
  rw [Ty.diagram_sub]
  exact contractTotal (diagramSegal C t) (weakSegal U t) v k

end

theorem exponentOfTerm (K : Shape I) (r : Witness B Γ (rezk D)) :
    Real M B Γ (rezk (.diagram K D)) := by
  let U := Derivation.fst r.typed
  let h := Diagram.form K U.regular.out.openPi.1
  let t := segalForm h
  refine discharge (rezkForm h) t (shapeSegal K U) ?_
  have s := t.newest
  have e := Derivation.snd r.typed
  rw [complete_sub,Ty.drop_inst] at e
  have k := e.witness.wk t
  rw [complete_sub] at k
  rw [isSegal_sub,Ty.diagram_sub] at s
  rw [rezk_sub,Ty.diagram_sub]
  exact asRezk s (exponentComplete s (weakSegal U t) k)

/-- RS 10.9, transferred with all extensionality instances discharged. -/
theorem theorem109 (K : Shape I) (Y : IsType B Γ D) (r : Real M B Γ (rezk D)) :
    Real M B Γ (rezk (.diagram K D)) := by
  let t := rezkForm Y
  refine discharge (rezkForm (Diagram.form K Y)) t r ?_
  have v := t.newest
  rw [rezk_sub] at v
  rw [rezk_sub,Ty.diagram_sub]
  exact exponentOfTerm K v.witness

end Shapes
end
end RSTT.Simplicial.Split.External.Real
