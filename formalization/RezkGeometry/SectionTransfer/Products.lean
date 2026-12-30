import SectionTransfer.LocalPaths

/-! RS 5.6 for the two products in RS 10.9, with the hornwise assumptions discharged. -/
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

theorem sectionSegal (t : IsType B Γ A)
    (r : Real M B (Γ.snoc (.diagram horn₂₁ A)) (filling (A.sub TSub.shift) (.var 0)).isContr) :
    Real M B Γ (isSegal A) := by
  let p := Diagram.form horn₂₁ t
  have u := p.newest
  rw [Ty.diagram_sub] at u
  let q : ExtensionData B (Γ.snoc (.diagram horn₂₁ A)) horn₂₁ triangle
      ((A.sub TSub.shift).ps .weaken) (Tm.var 0).openSection :=
    ⟨horn₂₁InSimplex,p.extend,(t.wk p).rebase (.enter p.extend.wf triangle),u.openSection⟩
  let h : IsType B Γ (.pi (.diagram horn₂₁ A) (filling (A.sub TSub.shift) (.var 0)).isContr) :=
    .piF p q.form.isContr
  refine withTerm (segalForm t) h (abstractPi p r) ?_
  have w := h.newest
  rw [Ty.sub,Ty.diagram_sub,Ty.isContr_sub,filling_sub,Ty.shift_sub] at w
  rw [isSegal_sub]
  exact fromGeneric (t.wk h) w.expand.witness

theorem ordinarySegal (X : IsType B Γ A) (U : HasType B Γ d (isSegal D)) :
    Real M B Γ (isSegal (A.arrow D)) := by
  let h := X.arr U.regular.out.openPi.1
  let l := Diagram.form horn₂₁ h
  have u := l.newest
  rw [Ty.diagram_sub,Ty.arrow_sub] at u
  let a := X.wk l
  let s := weakSegal (weakSegal U l) a
  let y := s.regular.out.openPi.1
  let k := piData y u
  let v := openFilling s.witness k.rightData.boundary
  let j := k.rightData.form
  refine sectionSegal h ?_
  rw [Ty.arrow_sub]
  exact retractContr (.mk k.iso.forward k.iso.backward k.iso.left)
    (useArrow (.piF a j.isContr) (Derivation.piF a j).isContr (weak j) (ofTerm v.lam.typed))

theorem shapeSegal (K : Shape I) (U : HasType B Γ d (isSegal D)) :
    Real M B Γ (isSegal (.diagram K D)) := by
  let h := Diagram.form K U.regular.out.openPi.1
  let l := Diagram.form horn₂₁ h
  have u := l.newest
  rw [Ty.diagram_sub,Ty.diagram_sub] at u
  let s := Internal.Shapes.overSegal K (weakSegal U l)
  let y := s.regular.out.openPi.1
  let k := shapeData l.extend y u
  refine sectionSegal h ?_
  rw [Ty.diagram_sub]
  exact retractContr (.mk k.iso.forward k.iso.backward k.iso.left)
    (extensionContr k.right (openFilling s.witness k.boundaryBody))

theorem asRezk (U : HasType B Γ d (isSegal D)) (r : Real M B Γ (Internal.complete D d)) :
    Real M B Γ (rezk D) := by
  let t := U.regular.out.openPi.1
  let h := completeForm t U
  refine withTerm (rezkForm t) h r ?_
  rw [rezk_sub]
  refine Witness.pair (rezkForm (t.wk h)).openSigma.2 (weakSegal U h) ?_
  have q := h.newest
  rw [complete_sub] at q
  rw [complete_sub,Ty.drop_inst]
  exact q.witness

end
end RSTT.Simplicial.Split.External.Real
