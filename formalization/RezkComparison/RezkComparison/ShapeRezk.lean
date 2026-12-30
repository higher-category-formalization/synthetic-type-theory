import RezkComparison.ShapeBasedFields

/-! RS 10.9 over an arbitrary shape, including dependent ambient parameters. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

namespace Shapes

section
variable (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D))
include C U F

def presentBased (z : HasType B Γ u (based (.diagram K D) c f)) :
    Σ v : Witness B Γ (pointBased K D d f), BasedMatch B Γ K D f u v.term := by
  let X := F.regular.ctx
  let S := overSegal K U
  let G := Derivation.fst z
  let q := presentIso C U F G (basedIso z)
  let i := q.1.typed.openSection
  let v := basedIntro S F.openSection G.openSection i
  let b := basedFst S F.openSection G.openSection i
  let e := basedSnd S F.openSection G.openSection i
  let p := (basedSecond (v.openShapeBeta X).sym).eqConv (homEq (.refl F.openSection) b)
  exact ⟨(Derivation.shapeLam X v).witness,
    ⟨b.sym.trans (.fstEq (v.openShapeBeta X).sym), q.2.trans ((Derivation.fstEq e.sym).trans p)⟩⟩

def collectBased (w : Relative.Funext B Γ (.empty I) K) (z : HasType B Γ v (pointBased K D d f)) :
    Σ u : Witness B Γ (based (.diagram K D) c f), BasedMatch B Γ K D f u.term v := by
  let X := F.regular.ctx
  let y := Derivation.fst z.openSection
  let G : HasType B Γ (Tm.extLam K v.openSection.fst) (.diagram K D) := Derivation.shapeLam X y
  let j := basedRetarget z.openSection (y.openShapeBeta X).sym
  let r := collectIso C U F G w (.shapeLam X j)
  let t := r.1.typed
  let k := basedIntro C F G t
  let h := basedFst C F G t
  let e := basedSnd C F G t
  let p := compCongr (isoArrow F G e.regular.out.2.1) (isoArrow F G t) (.fstEq e)
  let b := p.trans (r.2.trans (.fstEq (j.openShapeBeta X)))
  exact ⟨k.witness, ⟨h.openEq.trans (y.openShapeBeta X),b.eqConv (homEq (.refl F.openSection) h.openEq.sym)⟩⟩

omit U in
def detectBased (w : WeakFunext B Γ) (p : HasType B Γ u (based (.diagram K D) c f))
    (q : HasType B Γ v (based (.diagram K D) c f))
    (a : BasedMatch B Γ K D f u z) (b : BasedMatch B Γ K D f v z) :
    Path B Γ (based (.diagram K D) c f) u v := by
  let k := a.target.trans b.target.sym
  let e := F.regular.out.openExt.equal (.fst p) (.fst q) k
  let r := b.arrow.eqConv (homEq (.refl F.openSection) k.sym)
  let t := Derivation.fst p
  exact basedPath w C F p q e (compDetect (isoArrow F t (basedIso p))
    (isoArrow F t (basedRetarget q e.sym)) (a.arrow.trans r.sym))

def diagramBasedContr (w : WeakFunext B Γ) (ax : Relative.Funext B Γ (.empty I) K)
     (h : Witness B Γ (complete D d)) :
    Contr B Γ (based (.diagram K D) c f) := by
  let L := basedForm C F
  let R := pointBasedForm U F
  have p := L.newest
  have q := R.newest
  rw [based_sub,Ty.diagram_sub] at p
  rw [pointBased_sub] at q
  let i := presentBased (diagramSegal C L) (weakSegal U L) (wkDiagram F L) p
  let j := collectBased (diagramSegal C R) (weakSegal U R) (wkDiagram F R) (weak ax R) q
  have I : HasType B (Γ.snoc (based (.diagram K D) c f)) i.1.term
      ((pointBased K D d f).sub TSub.shift) := by rw [pointBased_sub]; exact i.1.typed
  have J : HasType B (Γ.snoc (pointBased K D d f)) j.1.term
      ((based (.diagram K D) c f).sub TSub.shift) := by rw [based_sub,Ty.diagram_sub]; exact j.1.typed
  refine bodyRetract L R I J ?_ ?_
  · let t := (TypedSubst.shift L.extend).snoc I
    have b := j.2.sub t
    have k := J.replace t
    simp only [Judgment.sub,Ty.sub_comp,Tm.sub_comp,TSub.shift_snoc] at b k
    rw [based_sub,Ty.diagram_sub] at k ⊢
    exact detectBased (diagramSegal C L) (wkDiagram F L) (w.wk L) k p b i.2
  · have e := h.typed.rebase (.enter F.regular.ctx.wf K)
    rw [Judgment.ps,complete_ps] at e
    exact R.openExt.contract (ax.atFamily .here R.openExt) (applyComplete e.witness F.openSection)

end

def diagramComplete (w : WeakFunext B Γ) (ax : Relative.Funext B Γ (.empty I) K)
    (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (r : Witness B Γ (complete D d)) :
    Witness B Γ (complete (.diagram K D) c) := by
  let Y := Diagram.form K U.regular.out.openPi.1
  have F := Y.newest
  have h := r.wk Y
  rw [Ty.diagram_sub] at F
  rw [complete_sub] at h
  apply Witness.lam
  rw [Ty.diagram_sub]
  exact diagramBasedContr (diagramSegal C Y) (weakSegal U Y) F (w.wk Y) (weak ax Y) h

/-- RS 10.9 with a shape as index. Only ambient ordinary and relative funext
are needed, because the proof uses a retraction of the total spaces. -/
def theorem109 (w : WeakFunext B Γ) (ax : Relative.Funext B Γ (.empty I) K) (r : Witness B Γ (rezk D)) :
    Witness B Γ (rezk (.diagram K D)) := by
  let s := Derivation.fst r.typed
  let u := overSegal K s
  let t := segalShape s.regular.ctx u.regular.out.openPi.1 u.witness ax
  have e := Derivation.snd r.typed
  rw [complete_sub,Ty.drop_inst] at e
  refine Witness.pair (rezkForm t.typed.regular.out.openPi.1).openSigma.2 t.typed ?_
  rw [complete_sub,Ty.drop_inst]
  exact diagramComplete w ax t.typed s e.witness

end Shapes
end RSTT.RezkComparison.Internal
