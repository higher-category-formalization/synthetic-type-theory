import Foundation.RSTT.Simplicial.Functors.Action

/-!
# RS 6.1, 6.2 and 6.5

The maps on edges and triangles are defined before any Segal witness
is chosen. Ordinary and shape components use the same triangle proof.
-/

namespace RSTT.Ordinary
variable {S : Signature} {n m l : Nat} {I : Cube S}

def Tm.postDiagram (K : Shape I) (g t : Tm S n m) :=
  Tm.extLam K (.app (g.ps .weaken) t.openSection)

theorem Ty.arrow_ps (A D : Ty S n m) (ρ : PSub S n l) :
    (A.arrow D).ps ρ = (A.ps ρ).arrow (D.ps ρ) := by
  rw [arrow, ps, mixed]
  rfl

theorem Ty.diagram_ps (K : Shape I) (A : Ty S n m) (ρ : PSub S n l) :
    (Ty.diagram K A).ps ρ = Ty.diagram K (A.ps ρ) := by
  simp only [Ty.diagram, Ty.shapePi, Ty.ps, Tm.ps, Ty.ps_comp, PSub.weaken_lift]

end RSTT.Ordinary

namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}

def appEq (F : TmEq B Γ f g (A.arrow D)) (X : TmEq B Γ x y A) :
    TmEq B Γ (f.app x) (g.app y) D := by
  have e := F.appCongr X
  rw [Ty.drop_inst] at e
  exact e

def enterArrow (F : HasType B Γ f (A.arrow D)) (K : Shape I) :
    HasType (B.over K) (Γ.ps .weaken) (f.ps .weaken) ((A.ps .weaken).arrow (D.ps .weaken)) := by
  rw [← Ty.arrow_ps]
  exact F.rebase (.enter F.regular.ctx.wf K)

def postcompose (F : HasType B Γ f (A.arrow D)) : DiagramAction B Γ A D where
  obj := f.app
  act := (f.ps .weaken).app
  typed := F.applyArrow
  congr {_} L {_ _} e := (enterArrow F L).arrowCongr e
  weak _ := rfl
  change t p := by rw [Tm.ps, Tm.ps_comp, weak_change]

def mapEdge (F : HasType B Γ f (A.arrow D)) (U : Edge B Γ A x y u) :
    Edge B Γ D (f.app x) (f.app y) (.postDiagram line f u) := (postcompose F).edge U

def mapTriangle (F : HasType B Γ f (A.arrow D)) (T : TwoCell B Γ A x y z u v i k) :
    TwoCell B Γ D (f.app x) (f.app y) (f.app z) (.postDiagram line f u)
      (.postDiagram line f v) (.postDiagram line f i) (.postDiagram triangle f k) :=
  (postcompose F).two T

theorem postDiagram_sub {l : Nat} (K : Shape I) (g f : Tm sig n m) (σ : TSub sig n m l) :
    (Tm.postDiagram K g f).sub σ = Tm.postDiagram K (g.sub σ) (f.sub σ) := by
  simp only [Tm.postDiagram, Tm.openSection, Tm.sub, Tm.mixed]

def induced (K : Shape I) (f : Tm sig n m) :=
  Tm.lam (.postDiagram K (f.sub TSub.shift) (.var 0))

def onHomBody (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A) :
    HasType B (Γ.snoc (hom A x y)) (.postDiagram line (f.sub TSub.shift) (.var 0))
      ((hom D (f.app x) (f.app y)).sub TSub.shift) := by
  let t := homForm X Y
  have r := t.newest
  rw [hom_sub] at r
  rw [hom_sub]
  exact (mapEdge (F.wkArrow t) ⟨X.wk t,Y.wk t,r⟩).arrow

def onHom (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A) :
    HasType B Γ (induced line f) ((hom A x y).arrow (hom D (f.app x) (f.app y))) :=
  .lam (homForm X Y) (onHomBody F X Y)

def onTrianglesBody (F : HasType B Γ f (A.arrow D)) (U : Edge B Γ A x y u)
    (V : Edge B Γ A y z v) (J : Edge B Γ A x z i) :
    HasType B (Γ.snoc (hom₂ A u v i)) (.postDiagram triangle (f.sub TSub.shift) (.var 0))
      ((hom₂ D (.postDiagram line f u) (.postDiagram line f v)
        (.postDiagram line f i)).sub TSub.shift) := by
  let t : IsType B Γ (hom₂ A u v i) := (triangleData U V J).form
  have r := t.newest
  rw [hom₂_sub] at r
  simp only [hom₂_sub, postDiagram_sub]
  exact (mapTriangle (F.wkArrow t) ⟨U.wk t,V.wk t,J.wk t,r⟩).triangle

def onTriangles (F : HasType B Γ f (A.arrow D)) (U : Edge B Γ A x y u)
    (V : Edge B Γ A y z v) (J : Edge B Γ A x z i) :
    HasType B Γ (induced triangle f) ((hom₂ A u v i).arrow (hom₂ D
      (.postDiagram line f u) (.postDiagram line f v) (.postDiagram line f i))) :=
  .lam (triangleData U V J).form (onTrianglesBody F U V J)

def onHomBeta (F : HasType B Γ f (A.arrow D)) (U : Edge B Γ A x y u) :
    TmEq B Γ (.app (induced line f) u) (.postDiagram line f u)
      (hom D (f.app x) (f.app y)) := by
  have e := Derivation.piBeta (homForm U.src U.tgt) (onHomBody F U.src U.tgt) U.arrow
  rw [Ty.drop_inst, postDiagram_sub, Tm.drop_inst] at e
  exact e

def onHomAt {s : Point sig n} (F : HasType B Γ f (A.arrow D)) (U : Edge B Γ A x y u)
    (hs : Typed B.cube s interval) :
    TmEq B Γ (.eval (.app (induced line f) u) s) (f.app (.eval u s)) D := by
  let w := F.regular.ctx.wf
  let L := postcompose F
  have k := (onHomBeta F U).openEq.trans (L.atEdge U (K := line) (.var 0))
  change TmEq (B.over line) (Γ.ps .weaken) ((induced line f).app u).openSection
    ((f.ps .weaken).app u.openSection) (D.ps .weaken) at k
  have e := k.atMember hs ⟨w,.truth⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at e
  exact e

def onTrianglesBeta (F : HasType B Γ f (A.arrow D)) (T : TwoCell B Γ A x y z u v i k) :
    TmEq B Γ (.app (induced triangle f) k) (.postDiagram triangle f k)
      (hom₂ D (.postDiagram line f u) (.postDiagram line f v) (.postDiagram line f i)) := by
  have e := Derivation.piBeta T.triangle.regular.out
    (onTrianglesBody F T.base T.side T.diag) T.triangle
  rw [Ty.drop_inst, postDiagram_sub, Tm.drop_inst] at e
  exact e

def mapIdentity (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) :
    TmEq B Γ (.postDiagram line f (identity x)) (identity (f.app x)) (hom D (f.app x) (f.app x)) :=
  (postcompose F).onIdentity X

def theorem61 (F : HasType B Γ f (A.arrow D))
    (C : HasType B Γ c (isSegal A)) (U : HasType B Γ d (isSegal D))
    (G : Edge B Γ A x y g) (H : Edge B Γ A y z h) :
    Path B Γ (hom D (f.app x) (f.app z))
      (comp d (f.app x) (f.app y) (f.app z) (.postDiagram line f g) (.postDiagram line f h))
      (.postDiagram line f (comp c x y z g h)) :=
  (postcompose F).preserves C U G H

/-- Definition 6.2 and its component at an ordinary argument. -/
abbrev transformation (A D : Ty sig n m) (f g : Tm sig n m) := hom (A.arrow D) f g

def component (a x : Tm sig n m) := Tm.extLam line (.app a.openSection (x.ps .weaken))

def evaluate (D : Ty sig n m) (X : HasType B Γ x A) : DiagramAction B Γ (A.arrow D) D where
  obj t := t.app x
  act t := t.app (x.ps .weaken)
  typed F := F.applyArrow X
  congr := by
    intro _ L t r e
    rw [Ty.arrow_ps] at e
    exact appEq e (.refl (X.rebase (.enter X.regular.ctx.wf L)))
  weak _ := rfl
  change t p := by rw [Tm.ps, Tm.ps_comp, weak_change]

def componentEdge (U : Edge B Γ (A.arrow D) f g a) (X : HasType B Γ x A) :
    Edge B Γ D (f.app x) (g.app x) (component a x) := (evaluate D X).edge U

def componentIdentity (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) :
    TmEq B Γ (component (identity f) x) (identity (f.app x)) (hom D (f.app x) (f.app x)) :=
  (evaluate D X).onIdentity F

def theorem65 (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : Edge B Γ (A.arrow D) f g a) (G : Edge B Γ (A.arrow D) g h b) (X : HasType B Γ x A) :
    Path B Γ (hom D (f.app x) (h.app x)) (component (comp c f g h a b) x)
      (comp d (f.app x) (g.app x) (h.app x) (component a x) (component b x)) :=
  ((evaluate D X).preserves C U F G).reverse

section
variable {s : Point sig n}

def shapeComponent (a : Tm sig n m) (s : Point sig n) :=
  Tm.extLam line (.eval a.openSection (s.subst .weaken))

def evaluateShape (D : Ty sig n m) (hs : Typed B.cube s I) (e : Holds B (K.atPoint s)) :
    DiagramAction B Γ (.diagram K D) D where
  obj t := t.eval s
  act t := t.eval (s.subst .weaken)
  typed F := Diagram.eval F hs e
  congr := by
    intro _ L t r j
    let m := BaseMap.enter e.context L (B := B)
    rw [Ty.diagram_ps] at j
    have a := Derivation.evalEq j (hs.subst m.typed) (m.holdsAt e)
    rw [Ty.ps_comp _ PSub.weaken (.single _), PSub.weaken_single, Ty.ps_id] at a
    exact a
  weak _ := rfl
  change t p := by rw [Tm.ps, Point.subst_comp, weak_change]

def shapeComponentEdge (U : Edge B Γ (.diagram K D) f g a) (hs : Typed B.cube s I)
    (e : Holds B (K.atPoint s)) : Edge B Γ D (f.eval s) (g.eval s) (shapeComponent a s) :=
  (evaluateShape D hs e).edge U

def shapeComponentIdentity (F : HasType B Γ f (.diagram K D)) (hs : Typed B.cube s I)
    (e : Holds B (K.atPoint s)) :
    TmEq B Γ (shapeComponent (identity f) s) (identity (f.eval s)) (hom D (f.eval s) (f.eval s)) :=
  (evaluateShape D hs e).onIdentity F

def theorem65Shape (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : Edge B Γ (.diagram K D) f g a) (G : Edge B Γ (.diagram K D) g h b)
    (hs : Typed B.cube s I) (e : Holds B (K.atPoint s)) :
    Path B Γ (hom D (f.eval s) (h.eval s)) (shapeComponent (comp c f g h a b) s)
      (comp d (f.eval s) (g.eval s) (h.eval s) (shapeComponent a s) (shapeComponent b s)) :=
  ((evaluateShape D hs e).preserves C U F G).reverse

end
end RSTT.Simplicial.Segal
