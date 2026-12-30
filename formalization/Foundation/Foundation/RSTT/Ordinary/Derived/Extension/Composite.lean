import Foundation.RSTT.Ordinary.Derived.Extension.Common

/-!
# RS v5, Theorem 4.4. Extension along a composite inclusion

For φ ⊆ ψ ⊆ χ and a family X on χ, extending a section a from φ to χ
is equivalent to choosing its extension f on ψ and then extending f
to χ. The boundary of the second extension is the evaluation f(t).
We work with the open boundary a(t) used in Figure 4.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ χ : Shape I} {X : Ty S (n+1) m} {a : Tm S (n+1) m}
  {f g : Tm S n m}

/-- Type of extensions on χ under the ordinary variable f for the section on ψ. -/
def Ty.extensionFiber (ψ χ : Shape I) (X : Ty S (n+1) m) : Ty S n (m+1) :=
  .ext ψ χ (X.sub TSub.shift) (Tm.var 0).openSection

def Ty.extensionStages (φ ψ χ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m) : Ty S n m :=
  .sigma (.ext φ ψ X a) (.extensionFiber ψ χ X)

theorem Ty.extensionFiber_inst (ψ χ : Shape I) (X : Ty S (n+1) m) (f : Tm S n m) :
    (extensionFiber ψ χ X).sub (TSub.one f) = .ext ψ χ X f.openSection := by
  rw [extensionFiber, sub, Tm.openSection_sub, TSub.ps_one, drop_inst]
  rfl

def Tm.splitExtension (ψ χ : Shape I) (f : Tm S n m) : Tm S n m :=
  .pair (.extLam ψ f.openSection) (.extLam χ f.openSection)

def Tm.joinExtension (χ : Shape I) (g : Tm S n m) : Tm S n m :=
  .extLam χ g.snd.openSection

theorem Ty.extensionStages_sub (φ ψ χ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m)
    (σ : TSub S n m l) :
    (extensionStages φ ψ χ X a).sub σ =
      extensionStages φ ψ χ (X.sub (TSub.ps .weaken σ)) (a.sub (TSub.ps .weaken σ)) := by
  simp only [extensionStages, extensionFiber, sub, sub_comp,
    TSub.ps_lift, TSub.shift_lift]
  rfl

theorem Tm.splitExtension_sub (ψ χ : Shape I) (f : Tm S n m) (σ : TSub S n m l) :
    (splitExtension ψ χ f).sub σ = splitExtension ψ χ (f.sub σ) := by
  simp only [splitExtension, sub, openSection_sub]

theorem Tm.joinExtension_sub (χ : Shape I) (g : Tm S n m) (σ : TSub S n m l) :
    (joinExtension χ g).sub σ = joinExtension χ (g.sub σ) := by
  simp only [joinExtension, sub, openSection_sub]

def Tm.splitExtensionMap (ψ χ : Shape I) : Tm S n m := .lam (.splitExtension ψ χ (.var 0))
def Tm.joinExtensionMap (χ : Shape I) : Tm S n m := .lam (.joinExtension χ (.var 0))

/-- The two inclusions and the formation premises of the composite extension. -/
structure CompositeExtension (B : Base T n) (Γ : Ctx S n m) {I : Cube S} (φ ψ χ : Shape I)
    (X : Ty S (n+1) m) (a : Tm S (n+1) m) where
  first : Shape.Inclusion T φ ψ
  second : Shape.Inclusion T ψ χ
  ctx : WFContext B Γ
  family : IsType (B.over χ) (Γ.ps .weaken) X
  boundary : HasType (B.over φ) (Γ.ps .weaken) a X

namespace CompositeExtension

variable (h : CompositeExtension B Γ φ ψ χ X a)

include h

def leftData : ExtensionData B Γ φ χ X a :=
  ⟨h.first.trans h.second, h.ctx, h.family, h.boundary⟩

def left : IsType B Γ (.ext φ χ X a) := h.leftData.form

def firstData : ExtensionData B Γ φ ψ X a :=
  ⟨h.first, h.ctx, h.family.restrict h.ctx.wf h.second, h.boundary⟩

def secondData (u : HasType B Γ f (.ext φ ψ X a)) :
    ExtensionData B Γ ψ χ X f.openSection :=
  ⟨h.second, h.ctx, h.family, u.openSection⟩

def fiber : IsType B (Γ.snoc (.ext φ ψ X a)) (.extensionFiber ψ χ X) := by
  let w := Derivation.snoc h.ctx h.firstData.form
  have u : HasType B _ (.var 0) (.ext φ ψ (X.sub TSub.shift) (a.sub TSub.shift)) := .var w 0
  exact .extF h.second w (h.family.weaken (w.rebase (.enter h.ctx.wf χ))) u.openSection

def right : IsType B Γ (.extensionStages φ ψ χ X a) :=
  .sigmaF h.firstData.form h.fiber

def forwardFirst (u : HasType B Γ f (.ext φ χ X a)) :
    HasType B Γ (.extLam ψ f.openSection) (.ext φ ψ X a) :=
  h.firstData.intro (u.openSection.restrict h.ctx.wf h.second) (u.openBoundary h.ctx.wf)

/-- On ψ, evaluation of the first component computes to the original section. -/
def forwardAgreement (u : HasType B Γ f (.ext φ χ X a)) :
    TmEq (B.over ψ) (Γ.ps .weaken) f.openSection (Tm.extLam ψ f.openSection).openSection X :=
  .sym (h.firstData.openIntro (u.openSection.restrict h.ctx.wf h.second) (u.openBoundary h.ctx.wf))

def forwardSecond (u : HasType B Γ f (.ext φ χ X a)) :
    HasType B Γ (.extLam χ f.openSection)
      ((Ty.extensionFiber ψ χ X).sub (TSub.one (.extLam ψ f.openSection))) := by
  rw [Ty.extensionFiber_inst]
  exact (h.secondData (h.forwardFirst u)).intro u.openSection (h.forwardAgreement u)

def forward (u : HasType B Γ f (.ext φ χ X a)) :
    HasType B Γ (.splitExtension ψ χ f) (.extensionStages φ ψ χ X a) :=
  .pair h.firstData.form h.fiber (h.forwardFirst u) (h.forwardSecond u)

def secondProjection (v : HasType B Γ g (.extensionStages φ ψ χ X a)) :
    HasType B Γ g.snd (.ext ψ χ X g.fst.openSection) := by
  have p := Derivation.snd v
  rw [Ty.extensionFiber_inst] at p
  exact p

/-- The two boundary equations compose after restricting the second one to φ. -/
def backwardAgreement (v : HasType B Γ g (.extensionStages φ ψ χ X a)) :
    TmEq (B.over φ) (Γ.ps .weaken) g.snd.openSection a X :=
  let e := (secondProjection v).openBoundary h.ctx.wf
  .trans (e.restrict h.ctx.wf h.first) ((Derivation.fst v).openBoundary h.ctx.wf)

def backward (v : HasType B Γ g (.extensionStages φ ψ χ X a)) :
    HasType B Γ (.joinExtension χ g) (.ext φ χ X a) :=
  h.leftData.intro (secondProjection v).openSection (h.backwardAgreement v)

def backwardForward (u : HasType B Γ f (.ext φ χ X a)) :
    TmEq B Γ (.joinExtension χ (.splitExtension ψ χ f)) f (.ext φ χ X a) := by
  have p := Derivation.sndBetaOf h.fiber (h.forwardFirst u) (h.forwardSecond u)
  rw [Ty.extensionFiber_inst] at p
  let e := (h.secondData (h.forwardFirst u)).openIntro u.openSection (h.forwardAgreement u)
  let q := h.leftData.congr (p.openEq.trans e) (h.backwardAgreement (h.forward u))
  exact .trans q (.sym (.extEta u))

/-- Compare fields starting at the original projections, so the second
comparison takes place in the fiber at g.1. -/
def forwardBackward (v : HasType B Γ g (.extensionStages φ ψ χ X a)) :
    TmEq B Γ (.splitExtension ψ χ (.joinExtension χ g)) g (.extensionStages φ ψ χ X a) := by
  let s := secondProjection v
  let e := h.leftData.openIntro s.openSection (h.backwardAgreement v)
  let b := (e.restrict h.ctx.wf h.second).trans (s.openBoundary h.ctx.wf)
  let p := h.firstData.congr b ((h.backward v).openBoundary h.ctx.wf)
  let x := (Derivation.extEta (.fst v)).trans (.sym p)
  let q := (h.secondData (.fst v)).congr e b
  have y := (Derivation.extEta s).trans (.sym q)
  rw [← Ty.extensionFiber_inst] at y
  exact .sym (.trans (.sigmaEta v) (h.fiber.pairCongr x y))

def weaken {W : Ty S n m} (w : WFContext B (Γ.snoc W)) :
    CompositeExtension B (Γ.snoc W) φ ψ χ (X.sub TSub.shift) (a.sub TSub.shift) :=
  let p := (h.left.weaken w).openExt
  ⟨h.first, h.second, w, p.family, p.boundary⟩

/-- RS v5, Theorem 4.4 (p. 21). Both maps and the judgmental
inverse laws are internal to the ordinary context. -/
def iso : JudgmentalIso B Γ (.ext φ χ X a) (.extensionStages φ ψ χ X a)
    (.splitExtensionMap ψ χ) (.joinExtensionMap χ) := by
  let u := Derivation.snoc h.ctx h.left
  let v := Derivation.snoc h.ctx h.right
  have x : HasType B _ (.var 0) ((Ty.ext φ χ X a).sub TSub.shift) := .var u 0
  have y : HasType B _ (.var 0) ((Ty.extensionStages φ ψ χ X a).sub TSub.shift) := .var v 0
  rw [Ty.extensionStages_sub] at y
  refine JudgmentalIso.ofBodies ?_ ?_ ?_ ?_
  · rw [Ty.extensionStages_sub]
    exact (h.weaken u).forward x
  · exact (h.weaken v).backward y
  · rw [Tm.joinExtension_sub]
    exact (h.weaken u).backwardForward x
  · rw [Tm.splitExtension_sub, Ty.extensionStages_sub]
    exact (h.weaken v).forwardBackward y

end CompositeExtension

end RSTT.Ordinary
