import Foundation.RSTT.Simplicial.Functors.Naturality
import Foundation.RSTT.Simplicial.Functors.ShapeComponents
import Foundation.RSTT.Simplicial.Segal.ShapeProducts

/-!
# Horizontal composition and the Gray interchanger (RS §6.3)

The two whiskered composites and the diagonal are transformations
from j ∘ f to k ∘ g. A second square computes the diagonal at x.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}

/-- The ordinary instance of 5.6 for a constant family. -/
def segalArrow (T : IsType B Γ A) (C : HasType B Γ c (isSegal D)) (ax : WeakFunext B Γ) :
    Witness B Γ (isSegal (A.arrow D)) := by
  let Y := C.regular.out.openPi.1
  have h := C.wk T
  simp only [Judgment.sub, isSegal_sub] at h
  exact ((theorem56Pi (Y.wk T) ax).typed.applyArrow (.lam T h)).witness

/-- The shape instance of 5.6 for a constant family. -/
def segalDiagram (K : Shape I) (C : HasType B Γ c (isSegal D))
    (ax : Relative.Funext B Γ (.empty I) K) :
    Witness B Γ (isSegal (.diagram K D)) := by
  let w := C.regular.ctx
  let Y := C.regular.out.openPi.1
  have h := C.rebase (.enter w.wf K)
  simp only [Judgment.ps, isSegal_ps] at h
  exact ((theorem56Shape w (Y.rebase (.enter w.wf K)) ax).typed.applyArrow (.shapeLam w h)).witness

def homEq (e : TmEq B Γ f x A) (r : TmEq B Γ g y A) : TyEq B Γ (hom A f g) (hom A x y) :=
  let w := e.regular.ctx.wf
  let d := homData e.regular.out.2.1 r.regular.out.2.1
  let t := endpoints e.regular.out.2.1 r.regular.out.2.1
  .extEq d.inclusion d.ctx (.tyRefl d.family)
    ((endpoints e.regular.out.2.2 r.regular.out.2.2).unique t.typed
      (t.first.trans (e.rebase (.enter w lo))) (t.second.trans (r.rebase (.enter w hi))))

namespace Gray

def horizontal (b a : Tm sig n m) := Tm.extLam line (.compose b.openSection a.openSection)
def left (j a : Tm sig n m) := Tm.extLam line (.compose (j.ps .weaken) a.openSection)
def right (b f : Tm sig n m) := Tm.extLam line (.compose b.openSection (f.ps .weaken))

variable (U : Edge B Γ (D.arrow E) j k b) (V : Edge B Γ (A.arrow D) f g a)

def edge : Edge B Γ (A.arrow E) (.compose j f) (.compose k g) (horizontal b a) :=
  (Pairing.compose B Γ A D E).edge U V

def componentEq (X : HasType B Γ x A) :
    TmEq B Γ (component (horizontal b a) x)
      ((Pairing.application B Γ D E).diag b (component a x))
      (hom E ((Tm.compose j f).app x) ((Tm.compose k g).app x)) := by
  let L := Pairing.compose B Γ A D E
  let M := Pairing.application B Γ D E
  let l := componentEdge (edge U V) X
  let d := componentEdge V X
  let r := M.edge U d
  let e := homEq (V.src.composeAt U.src X) (V.tgt.composeAt U.tgt X)
  refine (homData l.src l.tgt).equal l.arrow (.conv r.arrow (.tySym e)) ?_
  let p : Typed (B.over line).cube (.var 0) interval := .var 0
  have i := U.arrow.openSection
  have h := V.arrow.openSection
  rw [Ty.arrow_ps] at i h
  let t := X.rebase (.enter X.regular.ctx.wf line)
  have o : TmEq (B.over line) (Γ.ps .weaken) (horizontal b a).openSection
      (.compose b.openSection a.openSection) ((A.ps .weaken).arrow (E.ps .weaken)) := by
    rw [← Ty.arrow_ps]
    exact L.diagAt U V p
  exact ((evaluate E X).atEdge (edge U V) p).trans
    ((appEq o (.refl t)).trans ((h.composeAt i t).trans
      ((i.arrowCongr ((evaluate D X).atEdge V p).sym).trans (M.diagAt U d p).sym)))

/-- The full path of transformations. Either triangle also compares
its whiskered composite individually to the horizontal transformation. -/
def interchanger (C : HasType B Γ c (isSegal (A.arrow E))) :
    Path B Γ (transformation A E (.compose j f) (.compose k g))
      (comp c (.compose j f) (.compose j g) (.compose k g) (left j a) (right b g))
      (comp c (.compose j f) (.compose k f) (.compose k g) (right b f) (left k a)) :=
  (Pairing.compose B Γ A D E).compare U V C

/-- At a single argument only the final target needs to be Segal. -/
def atPoint (C : HasType B Γ c (isSegal E)) (X : HasType B Γ x A) :
    Path B Γ (hom E (j.app (f.app x)) (k.app (g.app x)))
      (comp c (j.app (f.app x)) (j.app (g.app x)) (k.app (g.app x))
        (.postDiagram line j (component a x)) (component b (g.app x)))
      (comp c (j.app (f.app x)) (k.app (f.app x)) (k.app (g.app x))
        (component b (f.app x)) (.postDiagram line k (component a x))) :=
  theorem66 U (componentEdge V X) C

end Gray
end RSTT.Simplicial.Segal
