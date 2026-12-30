import Foundation.RSTT.Ordinary.Derived.Identity.IsoEquiv
import Foundation.RSTT.Simplicial.Functors.Functor
import Foundation.RSTT.Ordinary.Derived.Extension.ProductFamily
import Foundation.RSTT.Ordinary.Derived.Extension.ShapeExchange

/-!
# RS 6.3 and (6.4)

Exchange already supplies both inverses. The remaining computation
identifies the exchanged boundary with the endpoints of a component.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}

def components (A D : Ty sig n m) (f g : Tm sig n m) :=
  Ty.pi A (hom (D.sub TSub.shift) f.expand g.expand)

def shapeComponents (K : Shape I) (D : Ty sig n m) (f g : Tm sig n m) :=
  Ty.shapePi K (hom (D.ps .weaken) f.openSection g.openSection)

namespace Components

abbrev data (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D)) :
    Exchange B Γ boundary₁ line A ((D.sub TSub.shift).ps .weaken)
      (ends (f.ps .weaken) (g.ps .weaken) (.var 0)) :=
  let h := homData F G
  ⟨h.inclusion, F.regular.out.openPi.1, h.family.openPi.2, h.boundary⟩

theorem expandWeak (f : Tm sig n m) : f.expand.ps .weaken = (f.ps .weaken).expand := by
  rw [Tm.expand, Tm.ps, Tm.mixed]
  rfl

def face (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D)) :
    TyEq B (Γ.snoc A) (.ext boundary₁ line ((D.sub TSub.shift).ps .weaken)
      (ends (f.ps .weaken) (g.ps .weaken) (.var 0)).expand)
      (hom (D.sub TSub.shift) f.expand g.expand) := by
  let h := (data F G).rightData
  refine .extEq h.inclusion h.ctx (.tyRefl h.family)
    ((endpoints F.expand G.expand).unique h.boundary ?_ ?_)
  · rw [expandWeak]
    exact (endpoints F G).first.expandEq
  · rw [expandWeak]
    exact (endpoints F G).second.expandEq

def boundary (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D)) :
    TyEq B Γ (.piExt boundary₁ line A ((D.sub TSub.shift).ps .weaken)
      (ends (f.ps .weaken) (g.ps .weaken) (.var 0))) (components A D f g) :=
  let t := F.regular.out.openPi.1
  .piEq t (.tyRefl t) (face F G)

def beta (U : Edge B Γ (A.arrow D) f g a) (X : HasType B Γ x A) :
    TmEq B Γ (.app (.app (.toPiMap line) a) x) (component a x) (hom D (f.app x) (g.app x)) := by
  let h := data U.src U.tgt
  let t := U.src.regular.out.openPi.1
  have e := Derivation.eqConv (h.forwardBeta U.arrow) (boundary U.src U.tgt)
  have k := (e.appCongr (.refl X))
  rw [hom_sub, Ty.drop_inst, Tm.expand_inst, Tm.expand_inst] at k
  have y := Derivation.piBeta t ((h.forwardBody U.arrow).conv (face U.src U.tgt)) X
  rw [hom_sub, Ty.drop_inst, Tm.expand_inst, Tm.expand_inst] at y
  have r : (.extLam line a.openSection.expand : Tm sig n (m+1)).sub (TSub.one x) =
      component a x := by rw [Tm.sub, TSub.ps_one, Tm.expand_inst]; rfl
  exact k.trans (r ▸ y)

end Components

def theorem63 (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D)) :
    JudgmentalIso B Γ (transformation A D f g) (components A D f g)
      (.toPiMap line) (.toExtMap line) :=
  (Components.data F G).iso.convertRight (Components.boundary F G)

def componentsEquiv (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D)) :
    Witness B Γ ((transformation A D f g).isEquiv (components A D f g) (.toPiMap line)) :=
  (theorem63 F G).isEquiv

end RSTT.Simplicial.Segal
