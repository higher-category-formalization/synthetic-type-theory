import RezkComparison.PointwiseIso

/-! Shape component calculations for RS 10.3 and 10.4. The empty boundary is checked explicitly. -/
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

variable {Y : Ty sig (n+1) m}

def ext (w : Relative.Funext B Γ (.empty I) K)
    (F : HasType B Γ f (.shapePi K Y)) (G : HasType B Γ g (.shapePi K Y))
    (p : Path (B.over K) (Γ.ps .weaken) Y f.openSection g.openSection) :
    Path B Γ (.shapePi K Y) f g := by
  let r := w.consequences.paths .here F G
  let h := r.typed.regular.out.openPi.1.openExt
  let u := genericMember (B := B) h.ctx.wf (.empty I)
  let k := Derivation.abortEq u (p.typed.restrict h.ctx.wf h.inclusion)
  exact (r.typed.applyArrow (h.intro p.typed (k.trans (.sym (.abortEq u h.boundary))))).witness

def weak (w : Relative.Funext B Γ (.empty I) K) (_a : IsType B Γ A) :
    Relative.Funext B (Γ.snoc A) (.empty I) K :=
  ⟨fun i p => w.atFamily (aboveTrans (.next .here) i) p⟩

theorem bi_ps {k : Nat} (A : Ty sig n m) (c x y f : Tm sig n m) (ρ : PSub sig n k) :
    (bi A c x y f).ps ρ = bi (A.ps ρ) (c.ps ρ) (x.ps ρ) (y.ps ρ) (f.ps ρ) := by
  simp only [bi, left, right, Ty.fiber, Ty.fiberField, Ty.ps, Tm.ps, Ty.mixed, Tm.mixed,
    hom_ps, identity_ps, pre, post, comp, chosen, Tm.expand]
  rfl

def overSegal (K : Shape I) (U : HasType B Γ d (isSegal D)) :
    HasType (B.over K) (Γ.ps .weaken) (d.ps .weaken) (isSegal (D.ps .weaken)) := by
  rw [← isSegal_ps]
  exact U.rebase (.enter U.regular.ctx.wf K)

def overDiagram (u : Edge B Γ (.diagram K D) f g a) :
    Edge (B.over K) (Γ.ps .weaken) (.diagram K (D.ps .weaken))
      (f.ps .weaken) (g.ps .weaken) (a.ps .weaken) := by
  rw [← Ty.diagram_ps]
  exact u.enter K

def generic (u : Edge B Γ (.diagram K D) f g a) :
    Edge (B.over K) (Γ.ps .weaken) (D.ps .weaken) f.openSection g.openSection
      (shapeComponent (a.ps .weaken) (.var 0)) :=
  shapeComponentEdge (overDiagram u) (.var 0) (genericMember u.src.regular.ctx.wf K)

theorem component_sub (a : Tm sig n m) (s : Point sig n) (σ : TSub sig n m l) :
    (shapeComponent a s).sub σ = shapeComponent (a.sub σ) s := by
  simp only [shapeComponent,Tm.sub,Tm.openSection_sub]

def diagramWeak (u : Edge B Γ (.diagram K D) f g a) (h : IsType B Γ E) :
    Edge B (Γ.snoc E) (.diagram K (D.sub TSub.shift))
      (f.sub TSub.shift) (g.sub TSub.shift) (a.sub TSub.shift) := by
  rw [← Ty.diagram_sub]
  exact u.wk h

def componentAp (hs : Typed B.cube s I) (e : Holds B (K.atPoint s))
    (F : HasType B Γ f (.diagram K D)) (p : Path B Γ (hom (.diagram K D) f f) a b) :
    Path B Γ (hom D (f.eval s) (f.eval s)) (shapeComponent a s) (shapeComponent b s) := by
  let t := homForm F F
  have l := t.newest
  rw [hom_sub, Ty.diagram_sub] at l
  have u := F.wk t
  rw [Judgment.sub, Ty.diagram_sub] at u
  have h := p.onBody (D := hom D (f.eval s) (f.eval s))
    (d := shapeComponent (.var 0) s) (by
      rw [hom_sub,Tm.sub]
      exact (shapeComponentEdge ⟨u,u,l⟩ hs e).arrow)
  rw [component_sub,component_sub] at h
  exact h

def atArgument (r : Common B Γ (.diagram K D) c f g a b)
    (U : HasType B Γ d (isSegal D)) (hs : Typed B.cube s I) (e : Holds B (K.atPoint s)) :
    Common B Γ D d (f.eval s) (g.eval s) (shapeComponent a s) (shapeComponent b s) :=
  r.map (evaluateShape D hs e) U (fun y p => componentAp hs e y p)



open ShapeExchange

def componentsBeta (u : Edge B Γ (.diagram K D) f g a) :
    TmEq (B.over K) (Γ.ps .weaken) (Tm.app (.lam (transpose line K (.var 0))) a).openSection
      (shapeComponent (a.ps .weaken) (.var 0)) (hom (D.ps .weaken) f.openSection g.openSection) := by
  let h := ShapeComponents.data u.src u.tgt
  let l := h.left.form
  have v := l.newest
  erw [ShapeExchange.left_shift boundary₁ line K (D.ps .weaken)
    (ends (f.ps .weaken) (g.ps .weaken) (.var 0))] at v
  have z := (h.weaken l.extend).forward v
  erw [← ShapeExchange.right_shift boundary₁ line K (D.ps .weaken)
    (ends (f.ps .weaken) (g.ps .weaken) (.var 0))] at z
  have q := Derivation.piBeta l z u.arrow
  erw [transpose_sub line K (.var 0) (TSub.one a), Ty.drop_inst] at q
  exact (q.eqConv (ShapeComponents.boundary u.src u.tgt)).openEq.trans (ShapeComponents.atGeneric u)

def componentExt (w : Relative.Funext B Γ (.empty I) K)
    (u : Edge B Γ (.diagram K D) f g a) (v : Edge B Γ (.diagram K D) f g b)
    (p : Path (B.over K) (Γ.ps .weaken) (hom (D.ps .weaken) f.openSection g.openSection)
      (shapeComponent (a.ps .weaken) (.var 0)) (shapeComponent (b.ps .weaken) (.var 0))) :
    Path B Γ (hom (.diagram K D) f g) a b :=
  let e := theorem63Shape u.src u.tgt
  let t := ext w (e.forward.applyArrow u.arrow) (e.forward.applyArrow v.arrow)
    (p.changeEnds (componentsBeta u).sym (componentsBeta v).sym)
  (t.ap e.backward).changeEnds (e.forward.cancelAt e.backward e.left u.arrow)
    (e.forward.cancelAt e.backward e.left v.arrow)

def assemble (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D))
    {j : Tm sig (n+1) m}
    (H : HasType (B.over K) (Γ.ps .weaken) j (hom (D.ps .weaken) f.openSection g.openSection)) :
    Edge B Γ (.diagram K D) f g (.app (.lam (transpose K line (.var 0))) (.extLam K j)) :=
  ⟨F,G,(theorem63Shape F G).backward.applyArrow (.shapeLam F.regular.ctx H)⟩

def assembleBeta (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D))
    {j : Tm sig (n+1) m}
    (H : HasType (B.over K) (Γ.ps .weaken) j (hom (D.ps .weaken) f.openSection g.openSection)) :
    TmEq (B.over K) (Γ.ps .weaken)
      (shapeComponent ((Tm.app (.lam (transpose K line (.var 0))) (.extLam K j)).ps .weaken) (.var 0)) j
      (hom (D.ps .weaken) f.openSection g.openSection) :=
  let e := theorem63Shape F G
  let k := e.backward.cancelAt e.forward e.right (.shapeLam F.regular.ctx H)
  (componentsBeta (assemble F G H)).sym.trans (k.openEq.trans (H.openShapeBeta F.regular.ctx))

def diagramSegalOver (C : HasType B Γ c (isSegal (.diagram K D))) :
    HasType (B.over K) (Γ.ps .weaken) (c.ps .weaken) (isSegal (.diagram K (D.ps .weaken))) := by
  rw [← Ty.diagram_ps]
  exact overSegal K C

def reflectCommon (w : Relative.Funext B Γ (.empty I) K)
    (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : Edge B Γ (.diagram K D) f g a) (G : Edge B Γ (.diagram K D) g f b)
    (r : Common (B.over K) (Γ.ps .weaken) (D.ps .weaken) (d.ps .weaken)
      f.openSection g.openSection (shapeComponent (a.ps .weaken) (.var 0))
        (shapeComponent (b.ps .weaken) (.var 0))) :
    Common B Γ (.diagram K D) c f g a b := by
  let s := diagramSegalOver C
  let t := overSegal K U
  let p := overDiagram F
  let q := overDiagram G
  let k := genericMember (B := B) F.src.regular.ctx.wf K
  refine ⟨C,F,G,componentExt w (composeEdge C F G) (idEdge F.src) ?_,
    componentExt w (composeEdge C G F) (idEdge F.tgt) ?_⟩
  · rw [identity_ps]
    exact (theorem65Shape s t p q (.var 0) k).concat (r.gf.concat
      (shapeComponentIdentity p.src (.var 0) k).sym.toPath)
  · rw [identity_ps]
    exact (theorem65Shape s t q p (.var 0) k).concat (r.fg.concat
      (shapeComponentIdentity q.src (.var 0) k).sym.toPath)


end Shapes
end RSTT.RezkComparison.Internal
