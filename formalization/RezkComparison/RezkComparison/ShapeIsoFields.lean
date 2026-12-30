import RezkComparison.ShapePointwiseIso
import RezkComparison.IsoExt

/-! Detecting equality by opening the component at the generic shape point. -/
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

def compAt (a : Tm sig n m) : Tm sig (n+1) m :=
  shapeComponent (a.ps .weaken) (.var 0)

theorem compAt_sub (a : Tm sig n m) (σ : TSub sig n m l) :
    (compAt a).sub (TSub.ps .weaken σ) = compAt (a.sub σ) := by
  rw [compAt,component_sub,compAt,Tm.mixed]

def compCongr (u : Edge B Γ (.diagram K D) f g a) (v : Edge B Γ (.diagram K D) f g b)
    (e : TmEq B Γ a b (hom (.diagram K D) f g)) :
    TmEq (B.over K) (Γ.ps .weaken) (compAt a) (compAt b)
      (hom (D.ps .weaken) f.openSection g.openSection) :=
  (componentsBeta u).sym.trans
    ((((theorem63Shape u.src u.tgt).forward.arrowCongr e).openEq).trans (componentsBeta v))

def compDetect (u : Edge B Γ (.diagram K D) f g a) (v : Edge B Γ (.diagram K D) f g b)
    (e : TmEq (B.over K) (Γ.ps .weaken) (compAt a) (compAt b)
      (hom (D.ps .weaken) f.openSection g.openSection)) :
    TmEq B Γ a b (hom (.diagram K D) f g) :=
  let t := theorem63Shape u.src u.tgt
  let ea := t.forward.applyArrow u.arrow
  let eb := t.forward.applyArrow v.arrow
  let p := ea.regular.out.openExt.equal ea eb ((componentsBeta u).trans (e.trans (componentsBeta v).sym))
  (t.forward.cancelAt t.backward t.left u.arrow).sym.trans
    ((t.backward.arrowCongr p).trans (t.forward.cancelAt t.backward t.left v.arrow))

def pointIso (K : Shape I) (D : Ty sig n m) (d f g : Tm sig n m) : Ty sig n m :=
  .shapePi K (isos (D.ps .weaken) (d.ps .weaken) f.openSection g.openSection)

theorem pointIso_sub (K : Shape I) (D : Ty sig n m) (d f g : Tm sig n m) (σ : TSub sig n m l) :
    (pointIso K D d f g).sub σ =
      pointIso K (D.sub σ) (d.sub σ) (f.sub σ) (g.sub σ) := by
  simp only [pointIso,Ty.shapePi,Ty.sub,Tm.sub,isos_sub,Ty.mixed,Tm.mixed,Tm.openSection_sub]

def pointIsoForm (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D)) :
    IsType B Γ (pointIso K D d f g) :=
  (emptyData F.regular.ctx (isosForm (overSegal K U) F.openSection G.openSection)).form

abbrev Match (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (K : Shape I)
    (D : Ty sig n m) (f g u v : Tm sig n m) :=
  TmEq (B.over K) (Γ.ps .weaken) (compAt u.fst) v.openSection.fst
    (hom (D.ps .weaken) f.openSection g.openSection)

def matchSub (h : Match B Γ K D f g u v) (t : TypedSubst B Γ Δ σ) :
    Match B Δ K (D.sub σ) (f.sub σ) (g.sub σ) (u.sub σ) (v.sub σ) := by
  have e := h.replaceEq (t.over K)
  simp only [compAt_sub,Tm.sub,Tm.openSection_sub,hom_sub,← Ty.mixed] at e
  exact e

def wkDiagram (F : HasType B Γ f (.diagram K D)) (h : IsType B Γ A) :
    HasType B (Γ.snoc A) (f.sub TSub.shift) (.diagram K (D.sub TSub.shift)) := by
  rw [← Ty.diagram_sub]
  exact F.wk h

end Shapes
end RSTT.RezkComparison.Internal
