import RezkComparison.ShapeRezk

/-! Localize inverse assembly at a single family of component-reflection hypotheses. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

def reflects (A D : Ty sig n m) (c d f g : Tm sig n m) : Ty sig n m :=
  .pi (hom (A.arrow D) f g) ((pointBi (A.sub TSub.shift) (D.sub TSub.shift)
    (d.sub TSub.shift) (f.sub TSub.shift) (g.sub TSub.shift) (.var 0)).arrow
    (bi ((A.sub TSub.shift).arrow (D.sub TSub.shift)) (c.sub TSub.shift)
      (f.sub TSub.shift) (g.sub TSub.shift) (.var 0)))

def reflectsAll (A D : Ty sig n m) (c d f : Tm sig n m) : Ty sig n m :=
  .pi (A.arrow D) (reflects (A.sub TSub.shift) (D.sub TSub.shift)
    (c.sub TSub.shift) (d.sub TSub.shift) (f.sub TSub.shift) (.var 0))

theorem reflects_sub (A D : Ty sig n m) (c d f g : Tm sig n m) (σ : TSub sig n m l) :
    (reflects A D c d f g).sub σ = reflects (A.sub σ) (D.sub σ)
      (c.sub σ) (d.sub σ) (f.sub σ) (g.sub σ) := by
  simp only [reflects,Ty.sub,hom_sub,Ty.arrow_sub,pointBi_sub,bi_sub,Ty.shift_sub,Tm.shift_sub]
  rfl

theorem reflectsAll_sub (A D : Ty sig n m) (c d f : Tm sig n m) (σ : TSub sig n m l) :
    (reflectsAll A D c d f).sub σ = reflectsAll (A.sub σ) (D.sub σ) (c.sub σ) (d.sub σ) (f.sub σ) := by
  simp only [reflectsAll,Ty.sub,Ty.arrow_sub,reflects_sub,Ty.shift_sub,Tm.shift_sub]
  rfl

def useReflection (r : HasType B Γ h (reflects A D c d f g))
    (e : Edge B Γ (A.arrow D) f g a) (v : HasType B Γ u (pointBi A D d f g a)) :
    Witness B Γ (bi (A.arrow D) c f g a) := by
  have b := Derivation.app r e.arrow
  simp only [Ty.arrow_sub,pointBi_sub,bi_sub,Ty.drop_inst,Tm.drop_inst] at b
  exact (b.applyArrow v).witness

def reflectAt (r : HasType B Γ h (reflectsAll A D c d f)) (G : HasType B Γ g (A.arrow D)) :
    HasType B Γ (h.app g) (reflects A D c d f g) := by
  have b := Derivation.app r G
  simp only [reflects_sub,Ty.drop_inst,Tm.drop_inst] at b
  exact b

section
variable (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
include C U F G

def reflectsForm : IsType B Γ (reflects A D c d f g) := by
  let t := homForm F G
  have a := t.newest
  rw [hom_sub,Ty.arrow_sub] at a
  let e := Edge.mk (F.wkArrow t) (G.wkArrow t) a
  exact .piF t ((pointForm (weakSegal U t) e).arr (biForm (arrowSegal C t) e))

omit G in
def reflectsAllForm : IsType B Γ (reflectsAll A D c d f) := by
  let t := F.regular.out
  have g := t.newest
  rw [Ty.arrow_sub] at g
  exact .piF t (reflectsForm (arrowSegal C t) (weakSegal U t) (F.wkArrow t) g)

def collectVia (r₀ : HasType B Γ h (reflects A D c d f g)) (z : HasType B Γ v (pointIso A D d f g)) :
    Σ u : Witness B Γ (isos (A.arrow D) c f g), Match B Γ A D f g u.term v := by
  let t := F.regular.out.openPi.1
  let p := Derivation.fst z.expand
  let a := assemble F G p
  let r := assembleBeta F G p
  let k := useReflection r₀ a (.lam t (retargetBi z.expand r.sym))
  let y := introIso C a k.typed
  exact ⟨y.witness,(compCongr (isoArrow F G y) a (introIsoBeta C a k.typed)).trans r⟩

def takeVia (r₀ : HasType B Γ h (reflects A D c d f g)) :
    Σ i : Witness B Γ ((pointIso A D d f g).arrow (isos (A.arrow D) c f g)),
      Match B (Γ.snoc (pointIso A D d f g)) (A.sub TSub.shift) (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) i.term.expand (.var 0) := by
  let R := pointIsoForm U F G
  have h := R.newest
  rw [pointIso_sub] at h
  have p₀ := r₀.wk R
  rw [Judgment.sub,reflects_sub] at p₀
  let k := collectVia (arrowSegal C R) (F.wkArrow R) (G.wkArrow R) p₀ h
  have r : HasType B (Γ.snoc (pointIso A D d f g)) k.1.term ((isos (A.arrow D) c f g).sub TSub.shift) := by
    rw [isos_sub,Ty.arrow_sub]
    exact k.1.typed
  refine ⟨(Derivation.lam R r).witness,?_⟩
  have e := r.expandLam
  rw [isos_sub,Ty.arrow_sub] at e
  let p := F.wkArrow R
  let q := G.wkArrow R
  exact (compCongr (isoArrow p q e.regular.out.2.1) (isoArrow p q k.1.typed) (.fstEq e)).trans k.2


omit G in
def collectTotalVia (r₀ : HasType B Γ h (reflectsAll A D c d f)) (z : HasType B Γ v (pointBased A D d f)) :
    Σ u : Witness B Γ (based (A.arrow D) c f), BasedMatch B Γ A D f u.term v := by
  let X := F.regular.out.openPi.1
  let y := Derivation.fst z.expand
  let G : HasType B Γ (Tm.lam v.expand.fst) (A.arrow D) := Derivation.lam X y
  let j := basedRetarget z.expand y.expandLam.sym
  let r := collectVia C F G (reflectAt r₀ G) (.lam X j)
  let t := r.1.typed
  let k := basedIntro C F G t
  let h := basedFst C F G t
  let e := basedSnd C F G t
  let p := compCongr (isoArrow F G e.regular.out.2.1) (isoArrow F G t) (.fstEq e)
  let b := p.trans (r.2.trans (.fstEq j.expandLam))
  exact ⟨k.witness, ⟨h.expandEq.trans y.expandLam,b.eqConv (homEq (.refl F.expand) h.expandEq.sym)⟩⟩

end

end RSTT.RezkComparison.Internal
