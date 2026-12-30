import SectionTransfer.Action
import ReedyModel.Parameter.Telescope

/-! In every parameter context the projections for horns and the two inverse triangles are trivial Reedy fibrations. -/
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

open RSTT.RezkComparison.Fillers

theorem internalChecks (t : IsType B Γ A) :
    Real M B Γ (rezk A) ↔ Real M B Γ (isSegal A) ∧ Real M B Γ (Fillers.criterion A) := by
  let v := segalForm t
  let z := criterionForm t
  let r := rezkForm t
  constructor
  · intro q
    have b := r.newest
    rw [rezk_sub] at b
    constructor
    · refine withTerm v r q ?_
      rw [isSegal_sub]
      exact (Derivation.fst b).witness
    · refine withTerm z r q ?_
      rw [criterion_sub]
      exact forgetRezk b.witness
  · rintro ⟨p,q⟩
    refine two r v z p q ?_
    let u := z.wk v
    have b := v.newest.wk u
    let Δ := ((Γ.snoc (isSegal A)).snoc ((Fillers.criterion A).sub TSub.shift))
    have j : HasType B Δ (.var 0) (((Fillers.criterion A).sub TSub.shift).sub TSub.shift) := u.newest
    simp only [Judgment.sub,isSegal_sub] at b
    simp only [criterion_sub] at j
    simp only [rezk_sub]
    exact makeRezk ((t.wk v).wk u) b.witness j.witness

def hornTest (A : Ty sig n m) :=
  Ty.pi (.diagram horn₂₁ A) (filling (A.sub TSub.shift) (.var 0)).isContr

def hornForm (t : IsType B Γ A) :
    IsType B (Γ.snoc (.diagram horn₂₁ A)) (filling (A.sub TSub.shift) (.var 0)) := by
  let p := Diagram.form horn₂₁ t
  have u := p.newest
  rw [Ty.diagram_sub] at u
  let q : ExtensionData B (Γ.snoc (.diagram horn₂₁ A)) horn₂₁ triangle
      ((A.sub TSub.shift).ps .weaken) (Tm.var 0).openSection :=
    ⟨horn₂₁InSimplex,p.extend,(t.wk p).rebase (.enter p.extend.wf triangle),u.openSection⟩
  exact q.form

theorem hornTest_sub (σ : TSub sig n m l) :
    (hornTest A).sub σ = hornTest (A.sub σ) := by
  simp only [hornTest,Ty.sub,Ty.diagram_sub,Ty.isContr_sub,filling_sub,Ty.shift_sub]
  rfl

theorem horns (t : IsType B Γ A) :
    Real M B Γ (isSegal A) ↔ Real M B Γ (hornTest A) := by
  let p := Diagram.form horn₂₁ t
  let h : IsType B Γ (hornTest A) := .piF p (hornForm t).isContr
  let j := segalForm t
  constructor
  · intro v
    refine withTerm h j v ?_
    have s := j.newest
    rw [isSegal_sub] at s
    rw [hornTest_sub]
    let u := Diagram.form horn₂₁ (t.wk j)
    have b := u.newest
    rw [Ty.diagram_sub] at b
    exact (fromSegalAt b (weakSegal s u).witness).lam
  · intro v
    refine withTerm j h v ?_
    have s := h.newest
    rw [hornTest_sub] at s
    rw [isSegal_sub]
    exact fromGeneric (t.wk h) s.expand.witness

/-- Existence includes both names, so the test is meaningful even without a
chosen interpretation of the diagram type or its family of fillers. -/
def Projection (M : Open.Model.{u} L) (B : Base (language L) n)
    (Γ : Ctx sig n m) (A : Ty sig n m) (P : Ty sig n (m+1)) : Prop :=
  ∀ ⦃W : Double.{u}⦄ ⦃e : Open.Env (stage B) m W⦄, Legal (@M.table) Γ e →
    ∃ (T : FamilyAt W) (Y : FamilyAt T.total),
      Named (@M.table) e A T ∧ Named (@M.table) (e.extend T) P Y ∧ Triv Y.projection

theorem projection_iff {P : Ty sig n (m+1)} (p : IsType B (Γ.snoc A) P) :
    Real M B Γ (.pi A P.isContr) ↔ Projection M B Γ A P := by
  let t := p.regular.ctx.openCtx.2
  let h := t.regular.ctx.wf
  constructor
  · intro r W e l
    obtain ⟨T,b⟩ := (M.result t).2 l
    obtain ⟨Y,q⟩ := (M.result p).2 (l.snoc h b)
    have k := Open.Relative.contr_name h q
    let f := Derivation.piF t p.isContr
    have v := atName r f l (.pi b k)
    exact ⟨T,Y,b,q,(Telescope.contractible Y.forget).mp
      ((Telescope.forallAt T.forget (Open.Relative.contr Y).forget).mp v)⟩
  · intro r W e l
    obtain ⟨T,Y,b,q,v⟩ := r l
    exact ⟨_,.pi b (Open.Relative.contr_name h q),
      (Telescope.forallAt T.forget (Open.Relative.contr Y).forget).mpr
      ((Telescope.contractible Y.forget).mpr v)⟩

/-- The conclusion holds for any designated pair of readings in a legal
environment. This form is useful for comparing a projection with a native
geometric map by a change of presentation. -/
theorem Projection.trivial {P : Ty sig n (m+1)} (r : Projection M B Γ A P)
    (p : IsType B (Γ.snoc A) P) {W : Double.{u}} {e : Open.Env (stage B) m W}
    (l : Legal (@M.table) Γ e) {T : FamilyAt W} {Y : FamilyAt T.total}
    (b : Named (@M.table) e A T) (q : Named (@M.table) (e.extend T) P Y) :
    Triv Y.projection := by
  let t := p.regular.ctx.openCtx.2
  let h := t.regular.ctx.wf
  let f := Derivation.piF t p.isContr
  have v := atName ((projection_iff p).mpr r) f l (.pi b (Open.Relative.contr_name h q))
  exact (Telescope.contractible Y.forget).mp
    ((Telescope.forallAt T.forget (Open.Relative.contr Y).forget).mp v)

def ReedyTests (M : Open.Model.{u} L) (B : Base (language L) n) (Γ : Ctx sig n m) (A : Ty sig n m) :=
  Projection M B Γ (.diagram horn₂₁ A) (filling (A.sub TSub.shift) (.var 0)) ∧
    Projection M B Γ A (Fillers.source (A.sub TSub.shift) (.var 0))

theorem tests_iff (t : IsType B Γ A) :
    Real M B Γ (rezk A) ↔ ReedyTests M B Γ A := by
  let v := t.wk t
  let z := Derivation.sigmaF v (arrowForm (t.newest.wk v) v.newest)
  exact (internalChecks t).trans (and_congr ((horns t).trans (projection_iff (hornForm t)))
    (projection_iff z))

theorem ordinaryTests (X : IsType B Γ A) (Y : IsType B Γ D)
    (r : ReedyTests M B Γ D) : ReedyTests M B Γ (A.arrow D) :=
  (tests_iff (X.arr Y)).mp (theorem109 X Y ((tests_iff Y).mpr r))

theorem shapeTests (K : Shape I) (Y : IsType B Γ D)
    (r : ReedyTests M B Γ D) : ReedyTests M B Γ (.diagram K D) :=
  (tests_iff (Diagram.form K Y)).mp (Shapes.theorem109 K Y ((tests_iff Y).mpr r))

end
end RSTT.Simplicial.Split.External.Real
