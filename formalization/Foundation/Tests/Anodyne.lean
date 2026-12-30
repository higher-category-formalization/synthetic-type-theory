import Foundation.RSTT.Segal

/-! Tests of RS 5.19–5.20 in the two orders used in §5 and Appendix A. -/
namespace Tests.Anodyne
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal

example (k : Fin 4) (ax : InnerAnodyne.Provides (Simplicial.horn 3 k) (simplex 3)) :
    InnerAnodyne (pushoutProduct (Simplicial.horn 3 k) (simplex 3) horn₂₁ triangle)
      ((simplex 3).product triangle) :=
  InnerAnodyne.pushoutRight (hornInSimplex _ _) .horn ax

example (m : Nat) (ax : InnerAnodyne.Provides (Simplicial.boundary m) (simplex m)) :
    InnerAnodyne
      (pushoutProduct (Simplicial.boundary m) (simplex m) (Simplicial.horn 2 1) (simplex 2))
      ((simplex m).product (simplex 2)) :=
  InnerAnodyne.pushoutRight (boundaryInSimplex m) .recursiveHorn ax

example {I : Cube sig} {χ ζ : Shape I} (k : Shape.Inclusion theory χ ζ)
    (ax : InnerAnodyne.Provides χ ζ) :
    InnerAnodyne (pushoutProduct horn₂₁ triangle χ ζ) (triangle.product ζ) :=
  InnerAnodyne.pushoutLeft .horn k ax

/-- A particular product boundary. No ambient extensionality scheme. -/
example {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}
    {a : Tm sig (n+1) m} {I : Cube sig} {χ ζ : Shape I} (k : Shape.Inclusion theory χ ζ)
    (s : Witness B Γ (isSegal A)) (h : HasType (B.over (pushoutProduct horn₂₁ triangle χ ζ))
      (Γ.ps .weaken) a (A.ps .weaken)) :
    Witness B Γ ((InnerAnodyne.premise .reverse χ ζ horn₂₁ triangle A a).arrow
      (Ty.ext (pushoutProduct horn₂₁ triangle χ ζ) (triangle.product ζ)
        (A.ps .weaken) a).isContr) :=
  let w := s.typed.regular.ctx
  let t := s.typed.regular.out.openPi.1
  InnerAnodyne.productRule .horn s
    (ProductExtension.reverse horn₂₁InSimplex k w (t.rebase (.enter w.wf _)) h)

end Tests.Anodyne
