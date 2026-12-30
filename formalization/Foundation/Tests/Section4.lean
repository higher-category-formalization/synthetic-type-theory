import Foundation.RSTT.Extension
import Foundation.RSTT.Simplicial

/-!
# Downstream uses of RS v5 Theorems 4.2–4.5

The family on the prism uses a variable section on the prism itself.
All boundary equations are judgmental.
-/
open RSTT RSTT.Ordinary RSTT.Simplicial

namespace Tests.Section4

def base : Base theory.bare 0 := ⟨CubeCtx.empty, []⟩
def w : WFContext base .nil := .nil .nil

def segment := Shape.full interval
def prism := (simplex 2).product segment
def sides := pushoutProduct horn₂₁ (simplex 2) boundary₁ segment
def context : Ctx sig 0 1 := Ctx.nil.snoc (.shapePi prism .unit)

def ctx : WFContext base context :=
  .snoc w (emptyData w (.unitF (w.rebase (.enter w.wf prism)))).form

def value : Tm sig 1 1 := (Tm.var 0).openSection
def fiber : Ty sig 1 1 := .path .unit value value

def atPoint : HasType (base.over prism) (context.ps .weaken) value .unit :=
  (Derivation.var ctx 0).openSection

def family : IsType (base.over prism) (context.ps .weaken) fiber :=
  .pathF (.unitF atPoint.regular.ctx) atPoint atPoint

def j : Shape.Inclusion theory horn₂₁ (simplex 2) := horn₂₁InSimplex
def k : Shape.Inclusion theory boundary₁ segment := .toFull _

def prescribed : HasType (base.over sides) (context.ps .weaken) (.refl value) fiber :=
  .introId (atPoint.restrict w.wf
    (.fromUnion (j.product (.refl _)) ((Shape.Inclusion.refl _).product k)))

open ProductExtension in
def prismMaps :
    JudgmentalIso base context (.ext sides prism fiber (.refl value))
      (iterated .direct horn₂₁ (simplex 2) boundary₁ segment fiber (.refl value))
      (.lam (curry .direct (simplex 2) segment (.var 0)))
      (.lam (uncurry .direct (simplex 2) segment (.var 0))) ×
    JudgmentalIso base context (.ext sides prism fiber (.refl value))
      (iterated .reverse boundary₁ segment horn₂₁ (simplex 2) fiber (.refl value))
      (.lam (curry .reverse segment (simplex 2) (.var 0)))
      (.lam (uncurry .reverse segment (simplex 2) (.var 0))) :=
  both j k ctx family prescribed

/- For a section f with prescribed a, specialize 4.3 to the family
   Y(t,x) = (f(t) = x). The boundary proof needs the boundary rule.
   This tests the input to the based-path construction of Prop. 4.8. -/
section
variable {S : Signature} {T : Language S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f : Tm S n m}

def based (X : Ty S (n+1) m) (f : Tm S n m) : Ty S (n+1) (m+1) :=
  .path (X.sub TSub.shift) (f.openSection.sub TSub.shift) (.var 0)

def basedPair (u : HasType B Γ f (.ext φ ψ X a)) :
    JudgmentalIso B Γ (.extSigma φ ψ X (based X f) a (.refl a))
      (.sigmaExt φ ψ X (based X f) a (.refl a)) (.toSigmaMap ψ) (.pairSectionMap ψ) := by
  let d := u.regular.out.openExt
  let v := Derivation.snoc d.family.regular.ctx d.family
  have b : HasType (B.over φ) (Γ.ps .weaken) (.refl a) ((based X f).sub (TSub.one a)) := by
    rw [based, Ty.sub, Ty.drop_inst, Tm.sub_comp]
    change HasType _ _ _ (.path X (f.openSection.sub Tm.var) a)
    rw [Tm.sub_id]
    exact .conv (.introId d.boundary) (.pathEq (.tyRefl d.boundary.regular.out)
      (.sym (u.openBoundary d.ctx.wf)) (.refl d.boundary))
  exact (PairExtension.mk d (.pathF (d.family.weaken v) (u.openSection.weaken v) (.var v 0)) b).iso
end

def stages : CompositeExtension base .nil horn₂₁ boundary₂ (simplex 2) .unit .unit :=
  ⟨horn₂₁InBoundary₂, boundary₂InSimplex, w,
    .unitF (w.rebase (.enter w.wf _)), .unit (w.rebase (.enter w.wf _))⟩

example : JudgmentalIso base .nil (.ext horn₂₁ (simplex 2) .unit .unit)
    (.extensionStages horn₂₁ boundary₂ (simplex 2) .unit .unit)
    (.splitExtensionMap boundary₂ (simplex 2)) (.joinExtensionMap (simplex 2)) :=
  stages.iso

def attach : UnionExtension base .nil horn₂₁ diagonal .unit .unit :=
  ⟨w, .unitF (w.rebase (.enter w.wf _)), .unit (w.rebase (.enter w.wf _))⟩

example : JudgmentalIso base .nil (.ext diagonal (horn₂₁.union diagonal) .unit .unit)
    (.ext (horn₂₁.inter diagonal) horn₂₁ .unit .unit)
    (.restrictUnionMap horn₂₁) (.glueUnionMap horn₂₁ diagonal .unit) :=
  attach.iso

end Tests.Section4
