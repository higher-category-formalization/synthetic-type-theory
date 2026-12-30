import Foundation.RSTT.Simplicial.Functors.Components

/-! # Component exchange over a shape (RS 6.3) -/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}

namespace ShapeComponents
open ShapeExchange

def data (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D)) :
    ShapeExchange B Γ boundary₁ line K (D.ps .weaken)
      (ends (f.ps .weaken) (g.ps .weaken) (.var 0)) :=
  let h := homData F G
  ⟨h.inclusion, F.regular.ctx, F.openSection.regular.out, h.boundary⟩

def branch {L : Shape interval} {t : Tm sig (n+1) m}
    (w : WF B.cube B.faces)
    (e : TmEq (B.over L) (Γ.ps .weaken) t (f.ps .weaken) ((Ty.diagram K D).ps .weaken)) :
    TmEq ((B.over K).over L) ((Γ.ps .weaken).ps .weaken)
      (ShapeExchange.flip t.openSection) (f.openSection.ps .weaken) ((D.ps .weaken).ps .weaken) := by
  have r := flipEq w e.openEq
  rw [Ty.ps_comp, moveLeft] at r
  have h : ShapeExchange.flip (f.ps .weaken).openSection = f.openSection.ps .weaken := by
    simp only [ShapeExchange.flip, Tm.openSection, Tm.ps, Tm.ps_comp]
    rfl
  rw [h] at r
  exact r

def faceEq (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D)) :
    TyEq (B.over K) (Γ.ps .weaken)
      (ShapeExchange.face (D.ps .weaken) boundary₁ line (ends (f.ps .weaken) (g.ps .weaken) (.var 0)))
      (hom (D.ps .weaken) f.openSection g.openSection) :=
  let h := data F G
  let w := F.regular.ctx.wf
  .extEq h.inclusion h.inner.ctx (.tyRefl h.inner.family)
    ((endpoints F.openSection G.openSection).unique h.boundaryBody
      (branch w (endpoints F G).first) (branch w (endpoints F G).second))

def boundary (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D)) :
    TyEq B Γ (.shapePi K (ShapeExchange.face (D.ps .weaken) boundary₁ line
      (ends (f.ps .weaken) (g.ps .weaken) (.var 0)))) (shapeComponents K D f g) :=
  let h := (data F G).right
  .extEq h.inclusion h.ctx (faceEq F G) (.refl h.boundary)

def atGeneric (U : Edge B Γ (.diagram K D) f g a) :
    TmEq (B.over K) (Γ.ps .weaken) (transpose line K a).openSection
      (shapeComponent (a.ps .weaken) (.var 0)) (hom (D.ps .weaken) f.openSection g.openSection) := by
  let h := data U.src U.tgt
  have e := (h.inner.intro (h.front U.arrow) (h.frontEq U.arrow)).openShapeBeta h.ctx
  have r := e.eqConv (faceEq U.src U.tgt)
  have k : ShapeExchange.flip a.openSection.openSection = (a.ps .weaken).openSection.eval
      ((Point.var (0 : Fin (n+1))).subst .weaken) := by
    simp only [ShapeExchange.flip, Tm.openSection, Tm.ps, Tm.ps_comp]
    rfl
  unfold shapeComponent
  rw [← k]
  exact r

def beta (U : Edge B Γ (.diagram K D) f g a) {s : Point sig n}
    (hs : Typed B.cube s I) (e : Holds B (K.atPoint s)) :
    TmEq B Γ (.eval (.app (.lam (transpose line K (.var 0))) a) s)
      (shapeComponent a s) (hom D (f.eval s) (g.eval s)) := by
  let h := data U.src U.tgt
  let l := h.left.form
  have u := l.newest
  erw [ShapeExchange.left_shift boundary₁ line K (D.ps .weaken)
    (ends (f.ps .weaken) (g.ps .weaken) (.var 0))] at u
  have v := (h.weaken l.extend).forward u
  erw [← ShapeExchange.right_shift boundary₁ line K (D.ps .weaken)
    (ends (f.ps .weaken) (g.ps .weaken) (.var 0))] at v
  have z := Derivation.piBeta l v U.arrow
  erw [transpose_sub line K (.var 0) (TSub.one a), Ty.drop_inst] at z
  have i := (z.eqConv (boundary U.src U.tgt)).openEq.trans (atGeneric U)
  have k := i.atMember hs e
  simp only [Judgment.ps, hom_ps, Tm.openSection, shapeComponent, Ty.ps_comp, Tm.ps,
    Tm.ps_comp, PSub.weaken_single, Ty.ps_id, Tm.ps_id] at k
  exact k

end ShapeComponents

def theorem63Shape (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D)) :
    JudgmentalIso B Γ (hom (.diagram K D) f g) (shapeComponents K D f g)
      (.lam (ShapeExchange.transpose line K (.var 0)))
      (.lam (ShapeExchange.transpose K line (.var 0))) :=
  (ShapeComponents.data F G).iso.convertRight (ShapeComponents.boundary F G)

def shapeComponentsEquiv (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D)) :
    Witness B Γ ((hom (.diagram K D) f g).isEquiv (shapeComponents K D f g)
      (.lam (ShapeExchange.transpose line K (.var 0)))) :=
  (theorem63Shape F G).isEquiv

end RSTT.Simplicial.Segal
