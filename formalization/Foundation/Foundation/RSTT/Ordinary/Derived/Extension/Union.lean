import Foundation.RSTT.Ordinary.Derived.Extension.Common

/-!
# RS v5, Theorem 4.5. Extension over a union

Fix a family X on φ ∨ ψ and a section a on ψ. Extending a to the union
amounts to extending its restriction to φ ∧ ψ over φ. We write a as
an open term at the generic point, so restriction leaves its syntax
unchanged. The inverse map glues the new section to a using Figure 3.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {X : Ty S (n+1) m} {a : Tm S (n+1) m}
  {f g : Tm S n m}

def Tm.restrictUnion (φ : Shape I) (f : Tm S n m) : Tm S n m :=
  .extLam φ f.openSection

def Tm.glueUnionBody (φ ψ : Shape I) (a : Tm S (n+1) m) (g : Tm S n m) : Tm S (n+1) m :=
  .glue (φ.atPoint (.var 0)) (ψ.atPoint (.var 0)) g.openSection a

def Tm.glueUnion (φ ψ : Shape I) (a : Tm S (n+1) m) (g : Tm S n m) : Tm S n m :=
  .extLam (φ.union ψ) (.glueUnionBody φ ψ a g)

theorem Tm.restrictUnion_sub (φ : Shape I) (f : Tm S n m) (σ : TSub S n m l) :
    (f.restrictUnion φ).sub σ = (f.sub σ).restrictUnion φ := by
  simp only [restrictUnion, sub, openSection_sub]

theorem Tm.glueUnion_sub (φ ψ : Shape I) (a : Tm S (n+1) m) (g : Tm S n m)
    (σ : TSub S n m l) :
    (glueUnion φ ψ a g).sub σ = glueUnion φ ψ (a.sub (TSub.ps .weaken σ)) (g.sub σ) := by
  simp only [glueUnion, glueUnionBody, sub, openSection_sub]

def Tm.restrictUnionMap (φ : Shape I) : Tm S n m :=
  .lam (.restrictUnion φ (.var 0))

def Tm.glueUnionMap (φ ψ : Shape I) (a : Tm S (n+1) m) : Tm S n m :=
  .lam (.glueUnion φ ψ (a.sub TSub.shift) (.var 0))

/-- The two shape inclusions and the overlap equation will be derived. -/
structure UnionExtension (B : Base T n) (Γ : Ctx S n m) {I : Cube S} (φ ψ : Shape I)
    (X : Ty S (n+1) m) (a : Tm S (n+1) m) where
  ctx : WFContext B Γ
  family : IsType (B.over (φ.union ψ)) (Γ.ps .weaken) X
  boundary : HasType (B.over ψ) (Γ.ps .weaken) a X

namespace UnionExtension

variable (h : UnionExtension B Γ φ ψ X a)

include h

def leftData : ExtensionData B Γ ψ (φ.union ψ) X a :=
  ⟨.unionRight φ ψ, h.ctx, h.family, h.boundary⟩

def rightData : ExtensionData B Γ (φ.inter ψ) φ X a :=
  ⟨.interLeft φ ψ, h.ctx, h.family.restrict h.ctx.wf (.unionLeft φ ψ),
    h.boundary.restrict h.ctx.wf (.interRight φ ψ)⟩

def left : IsType B Γ (.ext ψ (φ.union ψ) X a) := h.leftData.form

def right : IsType B Γ (.ext (φ.inter ψ) φ X a) := h.rightData.form

def forwardBody (u : HasType B Γ f (.ext ψ (φ.union ψ) X a)) :
    HasType (B.over φ) (Γ.ps .weaken) f.openSection X :=
  u.openSection.restrict h.ctx.wf (.unionLeft φ ψ)

def forwardBoundary (u : HasType B Γ f (.ext ψ (φ.union ψ) X a)) :
    TmEq (B.over (φ.inter ψ)) (Γ.ps .weaken) f.openSection a X :=
  (u.openBoundary h.ctx.wf).restrict h.ctx.wf (.interRight φ ψ)

def forward (u : HasType B Γ f (.ext ψ (φ.union ψ) X a)) :
    HasType B Γ (f.restrictUnion φ) (.ext (φ.inter ψ) φ X a) :=
  h.rightData.intro (h.forwardBody u) (h.forwardBoundary u)

/-- The boundary equation for g supplies agreement on φ ∧ ψ. -/
def backwardBody (v : HasType B Γ g (.ext (φ.inter ψ) φ X a)) :
    HasType (B.over (φ.union ψ)) (Γ.ps .weaken) (.glueUnionBody φ ψ a g) X :=
  let χ := φ.union ψ
  .glue (genericMember h.ctx.wf χ) h.family (overBranch χ h.ctx.wf v.openSection)
    (overBranch χ h.ctx.wf h.boundary) (overBranch χ h.ctx.wf (v.openBoundary h.ctx.wf))

def glueLeft (v : HasType B Γ g (.ext (φ.inter ψ) φ X a)) :
    TmEq (B.over φ) (Γ.ps .weaken) (.glueUnionBody φ ψ a g) g.openSection X :=
  let p := genericMember (B := B) h.ctx.wf φ
  .betaL p (includeMember (.unionLeft φ ψ) (.var 0) p) h.rightData.family
    (overBranch φ h.ctx.wf v.openSection) (overBranch φ h.ctx.wf h.boundary) (overBranch φ h.ctx.wf (v.openBoundary h.ctx.wf))

def backwardBoundary (v : HasType B Γ g (.ext (φ.inter ψ) φ X a)) :
    TmEq (B.over ψ) (Γ.ps .weaken) (.glueUnionBody φ ψ a g) a X :=
  let q := genericMember (B := B) h.ctx.wf ψ
  .betaR q (includeMember h.leftData.inclusion (.var 0) q) h.boundary.regular.out
    (overBranch ψ h.ctx.wf v.openSection) (overBranch ψ h.ctx.wf h.boundary) (overBranch ψ h.ctx.wf (v.openBoundary h.ctx.wf))

def backward (v : HasType B Γ g (.ext (φ.inter ψ) φ X a)) :
    HasType B Γ (.glueUnion φ ψ a g) (.ext ψ (φ.union ψ) X a) :=
  h.leftData.intro (h.backwardBody v) (h.backwardBoundary v)

/-- After restriction and gluing both branches agree with the original
section. Disjunction η identifies the resulting glue on the whole union. -/
def backwardForward (u : HasType B Γ f (.ext ψ (φ.union ψ) X a)) :
    TmEq B Γ (.glueUnion φ ψ a (f.restrictUnion φ)) f (.ext ψ (φ.union ψ) X a) :=
  let χ := φ.union ψ
  let cover := genericMember (B := B) h.ctx.wf χ
  let v := h.forward u
  let e := h.rightData.openIntro (h.forwardBody u) (h.forwardBoundary u)
  let d := Derivation.glueEq cover h.family (overBranch χ h.ctx.wf e)
    (overBranch χ h.ctx.wf (.sym (u.openBoundary h.ctx.wf))) (overBranch χ h.ctx.wf (v.openBoundary h.ctx.wf))
    (overBranch χ h.ctx.wf (.refl ((h.forwardBody u).restrict h.ctx.wf (.interLeft φ ψ))))
  let r := d.trans (.sym (.eta cover u.openSection))
  .trans (h.leftData.congr r (h.backwardBoundary v)) (.sym (.extEta u))

def forwardBackward (v : HasType B Γ g (.ext (φ.inter ψ) φ X a)) :
    TmEq B Γ ((Tm.glueUnion φ ψ a g).restrictUnion φ) g (.ext (φ.inter ψ) φ X a) :=
  let e := h.leftData.openIntro (h.backwardBody v) (h.backwardBoundary v)
  let d := (e.restrict h.ctx.wf (.unionLeft φ ψ)).trans (h.glueLeft v)
  .trans (h.rightData.congr d (h.forwardBoundary (h.backward v))) (.sym (.extEta v))

def weaken {W : Ty S n m} (w : WFContext B (Γ.snoc W)) :
    UnionExtension B (Γ.snoc W) φ ψ (X.sub TSub.shift) (a.sub TSub.shift) :=
  let data := (h.left.weaken w).openExt
  ⟨w, data.family, data.boundary⟩

/-- RS v5, Theorem 4.5. The equations hold for the composites of the
two functions in the ordinary language, with no extensionality premise. -/
def iso : JudgmentalIso B Γ (.ext ψ (φ.union ψ) X a) (.ext (φ.inter ψ) φ X a)
    (.restrictUnionMap φ) (.glueUnionMap φ ψ a) := by
  let wl := Derivation.snoc h.ctx h.left
  let wr := Derivation.snoc h.ctx h.right
  let u := Derivation.var wl 0
  let v := Derivation.var wr 0
  refine .ofBodies ((h.weaken wl).forward u) ((h.weaken wr).backward v) ?_ ?_
  · rw [Tm.glueUnion_sub, Tm.sub_comp]
    exact (h.weaken wl).backwardForward u
  · rw [Tm.restrictUnion_sub]
    exact (h.weaken wr).forwardBackward v

end UnionExtension

end RSTT.Ordinary
