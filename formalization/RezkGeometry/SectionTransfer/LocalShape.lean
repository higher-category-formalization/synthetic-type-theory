import RezkComparison.ShapeRezk

/-! Localize inverse assembly at a single shape family of component-reflection hypotheses. -/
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

def reflects (K : Shape I) (D : Ty sig n m) (c d f g : Tm sig n m) : Ty sig n m :=
  .pi (hom (.diagram K D) f g) ((pointBi K (D.sub TSub.shift)
    (d.sub TSub.shift) (f.sub TSub.shift) (g.sub TSub.shift) (.var 0)).arrow
    (bi (.diagram K (D.sub TSub.shift)) (c.sub TSub.shift)
      (f.sub TSub.shift) (g.sub TSub.shift) (.var 0)))

def reflectsAll (K : Shape I) (D : Ty sig n m) (c d f : Tm sig n m) : Ty sig n m :=
  .pi (.diagram K D) (reflects K (D.sub TSub.shift)
    (c.sub TSub.shift) (d.sub TSub.shift) (f.sub TSub.shift) (.var 0))

theorem reflects_sub (K : Shape I) (D : Ty sig n m) (c d f g : Tm sig n m) (σ : TSub sig n m l) :
    (reflects K D c d f g).sub σ = reflects K (D.sub σ)
      (c.sub σ) (d.sub σ) (f.sub σ) (g.sub σ) := by
  simp only [reflects,Ty.sub,hom_sub,Ty.diagram_sub,Ty.arrow_sub,pointBi_sub,bi_sub,Ty.shift_sub,Tm.shift_sub]
  rfl

theorem reflectsAll_sub (K : Shape I) (D : Ty sig n m) (c d f : Tm sig n m) (σ : TSub sig n m l) :
    (reflectsAll K D c d f).sub σ = reflectsAll K (D.sub σ) (c.sub σ) (d.sub σ) (f.sub σ) := by
  simp only [reflectsAll,Ty.sub,Ty.diagram_sub,reflects_sub,Ty.shift_sub,Tm.shift_sub]
  rfl

def useReflection (r : HasType B Γ h (reflects K D c d f g))
    (e : Edge B Γ (.diagram K D) f g a) (v : HasType B Γ u (pointBi K D d f g a)) :
    Witness B Γ (bi (.diagram K D) c f g a) := by
  have b := Derivation.app r e.arrow
  simp only [Ty.arrow_sub,Ty.diagram_sub,pointBi_sub,bi_sub,Ty.drop_inst,Tm.drop_inst] at b
  exact (b.applyArrow v).witness

def reflectAt (r : HasType B Γ h (reflectsAll K D c d f)) (G : HasType B Γ g (.diagram K D)) :
    HasType B Γ (h.app g) (reflects K D c d f g) := by
  have b := Derivation.app r G
  simp only [reflects_sub,Ty.drop_inst,Tm.drop_inst] at b
  exact b

section
variable (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D))
include C U F G

def reflectsForm : IsType B Γ (reflects K D c d f g) := by
  let t := homForm F G
  have a := t.newest
  rw [hom_sub,Ty.diagram_sub] at a
  let e := Edge.mk (wkDiagram F t) (wkDiagram G t) a
  exact .piF t ((pointForm (weakSegal U t) e).arr (biForm (diagramSegal C t) e))

omit G in
def reflectsAllForm : IsType B Γ (reflectsAll K D c d f) := by
  let t := F.regular.out
  have g := t.newest
  rw [Ty.diagram_sub] at g
  exact .piF t (reflectsForm (diagramSegal C t) (weakSegal U t) (wkDiagram F t) g)

def collectVia (r₀ : HasType B Γ h (reflects K D c d f g)) (z : HasType B Γ v (pointIso K D d f g)) :
    Σ u : Witness B Γ (isos (.diagram K D) c f g), Match B Γ K D f g u.term v := by
  let t := F.regular.ctx
  let p := Derivation.fst z.openSection
  let a := assemble F G p
  let r := assembleBeta F G p
  let k := useReflection r₀ a (.shapeLam t (retargetBi z.openSection r.sym))
  let y := introIso C a k.typed
  exact ⟨y.witness,(compCongr (isoArrow F G y) a (introIsoBeta C a k.typed)).trans r⟩

def takeVia (r₀ : HasType B Γ h (reflects K D c d f g)) :
    Σ i : Witness B Γ ((pointIso K D d f g).arrow (isos (.diagram K D) c f g)),
      Match B (Γ.snoc (pointIso K D d f g)) K (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) i.term.expand (.var 0) := by
  let R := pointIsoForm U F G
  have h := R.newest
  rw [pointIso_sub] at h
  have p₀ := r₀.wk R
  rw [Judgment.sub,reflects_sub] at p₀
  let k := collectVia (diagramSegal C R) (wkDiagram F R) (wkDiagram G R) p₀ h
  have r : HasType B (Γ.snoc (pointIso K D d f g)) k.1.term ((isos (.diagram K D) c f g).sub TSub.shift) := by
    rw [isos_sub,Ty.diagram_sub]
    exact k.1.typed
  refine ⟨(Derivation.lam R r).witness,?_⟩
  have e := r.expandLam
  rw [isos_sub,Ty.diagram_sub] at e
  let p := wkDiagram F R
  let q := wkDiagram G R
  exact (compCongr (isoArrow p q e.regular.out.2.1) (isoArrow p q k.1.typed) (.fstEq e)).trans k.2


omit G in
def collectTotalVia (r₀ : HasType B Γ h (reflectsAll K D c d f)) (z : HasType B Γ v (pointBased K D d f)) :
    Σ u : Witness B Γ (based (.diagram K D) c f), BasedMatch B Γ K D f u.term v := by
  let X := F.regular.ctx
  let y := Derivation.fst z.openSection
  let G : HasType B Γ (Tm.extLam K v.openSection.fst) (.diagram K D) := Derivation.shapeLam X y
  let j := basedRetarget z.openSection (y.openShapeBeta X).sym
  let r := collectVia C F G (reflectAt r₀ G) (.shapeLam X j)
  let t := r.1.typed
  let k := basedIntro C F G t
  let h := basedFst C F G t
  let e := basedSnd C F G t
  let p := compCongr (isoArrow F G e.regular.out.2.1) (isoArrow F G t) (.fstEq e)
  let b := p.trans (r.2.trans (.fstEq (j.openShapeBeta X)))
  exact ⟨k.witness, ⟨h.openEq.trans (y.openShapeBeta X),b.eqConv (homEq (.refl F.openSection) h.openEq.sym)⟩⟩

end

end Shapes
end RSTT.RezkComparison.Internal
