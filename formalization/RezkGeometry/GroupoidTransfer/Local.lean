import RezkTransfer
import RelativeYoneda.Assumptions
import OpenReedy.Relative

/-! Local interpretation of the single relative function extensionality
instance in RS 7.3, and the ordinary function paths needed for RS 10.2. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H : Ty sig n m} {f g c x y a : Tm sig n m}

namespace Real

/-- Substitute one realized assumption even when the conclusion in
the larger context itself required local semantic assumptions. -/
theorem discharge (t : IsType B Γ A) (h : IsType B Γ H)
    (r : Real M B Γ H) (v : Real M B (Γ.snoc H) (A.sub TSub.shift)) :
    Real M B Γ A := by
  intro W e l
  let xs : Assumptions M B Γ (Γ.snoc H) := .snoc .nil h r
  obtain ⟨e',q⟩ := xs.fill l
  obtain ⟨T,d⟩ := (M.result t).2 l
  exact ⟨T,d,atName v (t.wk h) (q.legal l) (q.keep d)⟩

theorem withTerm (t : IsType B Γ A) (h : IsType B Γ H)
    (r : Real M B Γ H) (v : Witness B (Γ.snoc H) (A.sub TSub.shift)) :
    Real M B Γ A :=
  discharge t h r (ofTerm v.typed)

theorem retractContr (k : JudgmentalRetract B Γ A D f g) (v : Real M B Γ D.isContr) :
    Real M B Γ A.isContr := by
  let t := k.inclusion.regular.out.openPi.1
  let h := k.retraction.regular.out.openPi.1.isContr
  refine withTerm t.isContr h v ?_
  have z := h.newest
  rw [Ty.isContr_sub] at z ⊢
  let j : JudgmentalRetract B (Γ.snoc D.isContr) (A.sub TSub.shift) (D.sub TSub.shift)
      (f.sub TSub.shift) (g.sub TSub.shift) :=
    ⟨k.inclusion.wkArrow h,k.retraction.wkArrow h,by
      have b := k.equation.wk h
      rw [Judgment.sub,Ty.arrow_sub,Tm.compose_sub] at b
      exact b⟩
  exact j.contract z.witness

section Relative
variable {I : Cube sig} {φ ψ : Shape I} {Y : Ty sig (n+1) m} {q : Tm sig (n+1) m}

/-- Read the specific family and boundary in this environment and take
the section proved by the Reedy interpretation of 4.6. -/
theorem relative46 (d : ExtensionData B Γ φ ψ Y q) :
    Real M B Γ (.relativeFunext φ ψ Y q) := by
  intro W e l
  obtain ⟨T,w⟩ := (M.result d.form).2 l
  cases w with
  | @ext _ _ _ _ _ _ _ _ _ _ U i b x y =>
    exact ⟨_,Open.Relative.formula_name i U b d.ctx.wf x y,⟨Open.Relative.section46 i U b⟩⟩

theorem extensionContr (d : ExtensionData B Γ φ ψ Y q)
    (v : Contr (B.over ψ) (Γ.ps .weaken) Y) :
    Real M B Γ (Ty.ext φ ψ Y q).isContr := by
  let h := d.relativeFunext
  refine withTerm d.form.isContr h (relative46 d) ?_
  have k := h.newest
  rw [Ty.relativeFunext,Ty.arrow_sub] at k
  exact (k.applyArrow ((Derivation.shapeLam d.ctx v.typed).wk h)).witness

open TriangleRetract in
theorem squareContr (d : Witness B Γ (isLocal A))
    (h : ExtensionData B Γ horn₂₁ square (A.ps .weaken) q) :
    Real M B Γ (Ty.ext horn₂₁ square (A.ps .weaken) q).isContr := by
  let j := Corner.product h
  have t := d.typed.rebase (.enter h.ctx.wf line)
  rw [Judgment.ps, isLocal_ps] at t
  have k : (A.ps .weaken).ps (ProductOrder.direct (U := interval) (V := interval)).pairSub =
      (A.ps .weaken).ps .weaken := by rw [Ty.ps_comp,Ty.ps_comp]; rfl
  refine retractContr (.mk j.iso.forward j.iso.backward j.iso.left)
    (extensionContr j.outerData ?_)
  simp only [ProductExtension.innerTy,k]
  exact localBody t.witness (by rw [← k]; exact j.innerData.boundary)

end Relative

theorem filling_sub {l : Nat} (A : Ty sig n m) (f : Tm sig n m) (σ : TSub sig n m l) :
    (filling A f).sub σ = filling (A.sub σ) (f.sub σ) := by
  simp only [filling,Ty.sub,← Ty.mixed,Tm.openSection_sub]

/-- Abstract the realized contraction over the generic horn, then use
the syntactic direction from horn fillings to the Segal predicate. -/
theorem discreteSegal (d : Witness B Γ (isDiscrete A)) :
    Real M B Γ (isSegal A) := by
  let t := d.typed.regular.out.openPi.1
  let p := Diagram.form horn₂₁ t
  have v := p.newest
  rw [Ty.diagram_sub] at v
  have s := (localOfDiscrete d).wk p
  rw [isLocal_sub] at s
  let a : IsType B (Γ.snoc (.diagram horn₂₁ A)) (A.sub TSub.shift) := t.wk p
  let k := Corner.retract a v.openSection
  let h : IsType B Γ (.pi (.diagram horn₂₁ A) (filling (A.sub TSub.shift) (.var 0)).isContr) :=
    .piF p k.inclusion.regular.out.openPi.1.isContr
  refine withTerm (segalForm t) h
    (abstractPi p (retractContr k (squareContr s k.retraction.regular.out.openPi.1.openExt))) ?_
  have w := h.newest
  rw [Ty.sub,Ty.diagram_sub,Ty.isContr_sub,filling_sub,Ty.shift_sub] at w
  rw [isSegal_sub]
  exact fromGeneric (t.wk h) w.expand.witness

/-- The actual function path needed by the inverse criterion, using
the local ordinary weak function extensionality realization. -/
theorem cancellation (s : HasType B Γ f (A.arrow D)) (t : HasType B Γ g (D.arrow A))
    (p : Ordinary.Path B (Γ.snoc A) (A.sub TSub.shift) ((g.sub TSub.shift).app f.expand) (.var 0)) :
    Real M B Γ (law A f g) :=
  let h := s.regular.out.openPi.1
  let r := (t.wkArrow h).applyArrow s.expand
  Assumptions.extensionality (s.composeArrow t) (.lam h h.newest)
    (ofTerm (p.changeEnds r.expandLam.sym h.newest.expandLam.sym).typed)

theorem cancelFiber (s : HasType B Γ f (A.arrow D)) (t : HasType B Γ g (D.arrow A))
    (p : Ordinary.Path B (Γ.snoc A) (A.sub TSub.shift) ((g.sub TSub.shift).app f.expand) (.var 0))
    (q : Ordinary.Path B (Γ.snoc D) (D.sub TSub.shift) ((f.sub TSub.shift).app g.expand) (.var 0))
    (u : HasType B Γ y D) : Real M B Γ (A.fiber D f y).isContr := by
  let h := s.isEquiv u.regular.out
  refine withTerm (s.fiber u).isContr h
    (equivalence s t (cancellation s t p) (cancellation t s q)) ?_
  have e := h.newest
  rw [Ty.isEquiv_sub] at e
  rw [Ty.isContr_sub,Ty.fiber_sub]
  exact e.witness.atFiber (u.wk h)

end Real

end
end RSTT.Simplicial.Split.External
