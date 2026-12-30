import RezkComparison.Invertible
import Foundation.RSTT.Functors

/-! Evaluation of inverse data and reflection of paths of transformations. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

def Common.map (L : DiagramAction B Γ A D) (r : Common B Γ A c x y f g)
    (U : HasType B Γ d (isSegal D))
    (act : ∀ {z a b}, HasType B Γ z A → Path B Γ (hom A z z) a b →
      Path B Γ (hom D (L.obj z) (L.obj z)) (L.map line a) (L.map line b)) :
    Common B Γ D d (L.obj x) (L.obj y) (L.map line f) (L.map line g) :=
  ⟨U, L.edge r.forward, L.edge r.backward,
   (L.preserves r.segal U r.forward r.backward).concat
     ((act r.forward.src r.gf).concat (L.onIdentity r.forward.src).toPath),
   (L.preserves r.segal U r.backward r.forward).concat
     ((act r.forward.tgt r.fg).concat (L.onIdentity r.forward.tgt).toPath)⟩

def Common.changeInverse (r : Common B Γ A c x y f g) (e : TmEq B Γ h g (hom A y x)) :
    Common B Γ A c x y f h :=
  ⟨r.segal, r.forward, ⟨r.forward.tgt,r.forward.src,e.regular.out.2.1⟩,
   ((composition r.segal r.forward r.backward).preAp r.forward.arrow e.toPath.typed).witness.concat r.gf,
   ((composition r.segal r.backward r.forward).postAp e.toPath.typed r.forward.arrow).witness.concat r.fg⟩

theorem component_sub (a x : Tm sig n m) (σ : TSub sig n m l) :
    (component a x).sub σ = component (a.sub σ) (x.sub σ) := by
  simp only [component,Tm.sub,Tm.openSection_sub,Tm.mixed]

def componentAp (X : HasType B Γ x A) (F : HasType B Γ f (A.arrow D))
    (p : Path B Γ (hom (A.arrow D) f f) a b) :
    Path B Γ (hom D (f.app x) (f.app x)) (component a x) (component b x) := by
  let t := homForm F F
  have e := t.newest
  rw [hom_sub, Ty.arrow_sub] at e
  let u := F.wkArrow t
  have h := p.onBody (D := hom D (f.app x) (f.app x))
    (d := component (.var 0) (x.sub TSub.shift)) (by
      rw [hom_sub,Tm.sub]
      exact (componentEdge ⟨u,u,e⟩ (X.wk t)).arrow)
  rw [component_sub,component_sub,Tm.drop_inst,Tm.drop_inst] at h
  exact h

def Common.atArgument (r : Common B Γ (A.arrow D) c f g a b)
    (U : HasType B Γ d (isSegal D)) (X : HasType B Γ x A) :
    Common B Γ D d (f.app x) (g.app x) (component a x) (component b x) :=
  r.map (evaluate D X) U (fun y p => componentAp X y p)

def arrowWeak (u : Edge B Γ (A.arrow D) f g a) (h : IsType B Γ E) :
    Edge B (Γ.snoc E) ((A.sub TSub.shift).arrow (D.sub TSub.shift))
      (f.sub TSub.shift) (g.sub TSub.shift) (a.sub TSub.shift) := by
  rw [← Ty.arrow_sub]
  exact u.wk h

def atGeneric (u : Edge B Γ (A.arrow D) f g a) :
    Edge B (Γ.snoc A) (D.sub TSub.shift) f.expand g.expand
      (component (a.sub TSub.shift) (.var 0)) :=
  let t := u.src.regular.out.openPi.1
  componentEdge (arrowWeak u t) t.newest

def componentsBeta (u : Edge B Γ (A.arrow D) f g a) :
    TmEq B (Γ.snoc A) (Tm.app (.toPiMap line) a).expand (component (a.sub TSub.shift) (.var 0))
      (hom (D.sub TSub.shift) f.expand g.expand) := by
  let t := u.src.regular.out.openPi.1
  exact Components.beta (arrowWeak u t) t.newest

def componentExt (w : WeakFunext B Γ)
    (u : Edge B Γ (A.arrow D) f g a) (v : Edge B Γ (A.arrow D) f g b)
    (p : Path B (Γ.snoc A) (hom (D.sub TSub.shift) f.expand g.expand)
      (component (a.sub TSub.shift) (.var 0)) (component (b.sub TSub.shift) (.var 0))) :
    Path B Γ (hom (A.arrow D) f g) a b :=
  let e := theorem63 u.src u.tgt
  let t := Functions.ext w (e.forward.applyArrow u.arrow) (e.forward.applyArrow v.arrow)
    (p.changeEnds (componentsBeta u).sym (componentsBeta v).sym)
  (t.ap e.backward).changeEnds (e.forward.cancelAt e.backward e.left u.arrow)
    (e.forward.cancelAt e.backward e.left v.arrow)

def assemble (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
    {j : Tm sig n (m+1)} (H : HasType B (Γ.snoc A) j (hom (D.sub TSub.shift) f.expand g.expand)) :
    Edge B Γ (A.arrow D) f g (.app (.toExtMap line) (.lam j)) :=
  ⟨F,G,(theorem63 F G).backward.applyArrow (.lam F.regular.out.openPi.1 H)⟩

def assembleBeta (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
    {j : Tm sig n (m+1)} (H : HasType B (Γ.snoc A) j (hom (D.sub TSub.shift) f.expand g.expand)) :
    TmEq B (Γ.snoc A)
      (component ((Tm.app (.toExtMap line) (.lam j)).sub TSub.shift) (.var 0)) j
      (hom (D.sub TSub.shift) f.expand g.expand) :=
  let e := theorem63 F G
  let k := e.backward.cancelAt e.forward e.right (.lam F.regular.out.openPi.1 H)
  (componentsBeta (assemble F G H)).sym.trans (k.expandEq.trans H.expandLam)

def reflectCommon (w : WeakFunext B Γ) (C : HasType B Γ c (isSegal (A.arrow D)))
    (U : HasType B Γ d (isSegal D)) (F : Edge B Γ (A.arrow D) f g a)
    (G : Edge B Γ (A.arrow D) g f b)
    (r : Common B (Γ.snoc A) (D.sub TSub.shift) (d.sub TSub.shift)
      f.expand g.expand (component (a.sub TSub.shift) (.var 0))
        (component (b.sub TSub.shift) (.var 0))) :
    Common B Γ (A.arrow D) c f g a b := by
  let X := F.src.regular.out.openPi.1
  have s := C.wk X
  rw [Judgment.sub,isSegal_sub,Ty.arrow_sub] at s
  have t := U.wk X
  rw [Judgment.sub,isSegal_sub] at t
  let p := arrowWeak F X
  let q := arrowWeak G X
  refine ⟨C,F,G,componentExt w (composeEdge C F G) (idEdge F.src) ?_,
    componentExt w (composeEdge C G F) (idEdge F.tgt) ?_⟩
  · rw [comp_sub,identity_sub]
    exact (theorem65 s t p q X.newest).concat (r.gf.concat
      (componentIdentity p.src X.newest).sym.toPath)
  · rw [comp_sub,identity_sub]
    exact (theorem65 s t q p X.newest).concat (r.fg.concat
      (componentIdentity q.src X.newest).sym.toPath)


end RSTT.RezkComparison.Internal
