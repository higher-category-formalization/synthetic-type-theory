import Foundation.RSTT.Yoneda
import Foundation.RSTT.Covariant
import Foundation.RSTT.Identity
import Foundation.RSTT.Simplicial
import Foundation.RSTT.Segal
import Foundation.RSTT.Functors

/-! Open tests for strict fillers and closure of Segal types under both products. -/
namespace SegalPilot
open RSTT RSTT.Ordinary RSTT.Ordinary.Relative RSTT.Simplicial

variable {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {k : Tm sig n m}

def horn (h : IsType B Γ A) (u : HasType B Γ k (.diagram horn₂₁ A)) :
    ExtensionData B Γ horn₂₁ (simplex 2) (A.ps .weaken) k.openSection :=
  ⟨horn₂₁InSimplex, h.regular.ctx, h.rebase (.enter h.regular.ctx.wf _), u.openSection⟩

example (r : Consequences B Γ horn₂₁ (simplex 2)) (h : IsType B Γ A)
    (u : HasType B Γ k (.diagram horn₂₁ A)) :
    Witness B Γ (.relativeFunext horn₂₁ (simplex 2) (A.ps .weaken) k.openSection) :=
  r.funext.atFamily .here (horn h u)

example (r : Funext B Γ horn₂₁ (simplex 2)) (h : IsType B Γ A)
    (u : HasType B Γ k (.diagram horn₂₁ A)) :
    Witness B Γ ((Ty.shapePi (simplex 2) ((A.ps .weaken).truncated 2)).arrow
      ((Ty.ext horn₂₁ (simplex 2) (A.ps .weaken) k.openSection).truncated 2)) :=
  truncationRule r (horn h u) 2

example (h : IsType B Γ A) (u : HasType B Γ k (.diagram horn₂₁ A)) :
    Witness B Γ ((Ty.ext horn₂₁ (simplex 2) (A.ps .weaken) k.openSection).isEquiv
      ((Ty.diagram (simplex 2) A).fiber (.diagram horn₂₁ A) (.restriction horn₂₁) k)
      (Projection.inclusion (.joinExtensionMap (simplex 2)) k)) :=
  Segal.fillingEquiv h u

example {Y : Ty sig n (m+1)} (y : IsType B (Γ.snoc A) Y) (p : Segal.WeakFunext B Γ) :
    Witness B Γ ((Ty.pi A (Segal.isSegal Y)).arrow (Segal.isSegal (.pi A Y))) :=
  Segal.theorem56Pi y p

example {I : Cube sig} {K : Shape I} {F : Ty sig (n+1) m}
    (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) F)
    (p : Funext B Γ (.empty I) K) :
    Witness B Γ ((Ty.shapePi K (Segal.isSegal F)).arrow (Segal.isSegal (.shapePi K F))) :=
  Segal.theorem56Shape w y p

open Segal in
example {Y : Ty sig n (m+1)} (y : IsType B (Γ.snoc A) Y) :
    Witness B Γ ((Ty.pi A (isSegal Y)).arrow
      ((piAssumption A Y).arrow (isSegal (.pi A Y)))) :=
  rule56Pi y

open Segal in
example {I : Cube sig} {K : Shape I} {F : Ty sig (n+1) m}
    (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) F) :
    Witness B Γ ((Ty.shapePi K (isSegal F)).arrow
      ((shapeAssumption K F).arrow (isSegal (.shapePi K F)))) :=
  rule56Shape w y

end SegalPilot
