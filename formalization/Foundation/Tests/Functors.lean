import Foundation.RSTT.Functors

/-! RS §6 with open arguments. The final test uses 5.6 to supply
the Segal structure on the transformation type's ambient arrow type. -/
namespace Tests.Functors
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal

variable {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

example (F : HasType B Γ i (A.arrow D)) (U : Edge B Γ A x y f) (V : Edge B Γ A y z g)
    (H : Edge B Γ A x z h) :
    HasType B Γ (induced triangle i) ((hom₂ A f g h).arrow
      (hom₂ D (.postDiagram line i f) (.postDiagram line i g) (.postDiagram line i h))) :=
  onTriangles F U V H

example (F : HasType B Γ i (A.arrow D)) (U : Edge B Γ A x y f)
    (hs : Typed B.cube s interval) :
    TmEq B Γ (.eval (.app (induced line i) f) s) (i.app (.eval f s)) D :=
  onHomAt F U hs

example (U : Edge B Γ (A.arrow D) f g a) (X : HasType B Γ x A) :
    TmEq B Γ (.app (.app (.toPiMap line) a) x) (component a x) (hom D (f.app x) (g.app x)) :=
  Components.beta U X

example (U : Edge B Γ (.diagram K D) f g a) (hs : Typed B.cube s I) (e : Holds B (K.atPoint s)) :
    TmEq B Γ (.eval (.app (.lam (ShapeExchange.transpose line K (.var 0))) a) s)
      (shapeComponent a s) (hom D (f.eval s) (g.eval s)) :=
  ShapeComponents.beta U hs e

example (U : Edge B Γ (.diagram K D) f g a) (V : Edge B Γ (.diagram K D) g h b)
    (C : HasType B Γ c (isSegal D)) (ax : Relative.Funext B Γ (.empty I) K)
    (hs : Typed B.cube s I) (e : Holds B (K.atPoint s)) :
    let w := (segalDiagram K C ax).term
    Path B Γ (hom D (f.eval s) (h.eval s)) (shapeComponent (comp w f g h a b) s)
      (comp c (f.eval s) (g.eval s) (h.eval s) (shapeComponent a s) (shapeComponent b s)) :=
  theorem65Shape (segalDiagram K C ax).typed C U V hs e

example (U : Edge B Γ (A.arrow D) f g a) (V : Edge B Γ A x y k)
    (C : HasType B Γ c (isSegal D)) :
    Path B Γ (hom D (f.app x) (g.app y))
      (comp c (f.app x) (f.app y) (g.app y) (.postDiagram line f k) (component a y))
      (comp c (f.app x) (g.app x) (g.app y) (component a x) (.postDiagram line g k)) :=
  theorem66 U V C

example (U : Edge B Γ (D.arrow E) j k b) (V : Edge B Γ (A.arrow D) f g a)
    (X : HasType B Γ x A) :
    TmEq B Γ (component (Gray.horizontal b a) x)
      ((Pairing.application B Γ D E).diag b (component a x))
      (hom E ((Tm.compose j f).app x) ((Tm.compose k g).app x)) :=
  Gray.componentEq U V X

example (U : Edge B Γ (D.arrow E) j k b) (V : Edge B Γ (A.arrow D) f g a)
    (C : HasType B Γ c (isSegal E)) (ax : WeakFunext B Γ) :
    let w := (segalArrow V.src.regular.out.openPi.1 C ax).term
    Path B Γ (transformation A E (.compose j f) (.compose k g))
      (comp w (.compose j f) (.compose j g) (.compose k g) (Gray.left j a) (Gray.right b g))
      (comp w (.compose j f) (.compose k f) (.compose k g) (Gray.right b f) (Gray.left k a)) :=
  Gray.interchanger U V (segalArrow V.src.regular.out.openPi.1 C ax).typed

end Tests.Functors
