import Foundation.RSTT.Ordinary.Derived.Extension.Common

/-!
# RS v5, Theorem 4.3. Extensions of dependent pairs

The free `x(t)` in the printed type of `b` on p. 21 is read as `a(t)`,
as required by the prescribed pair. The family `Y` is a type under
`x : X(t)`. Over a variable section `f`, its boundary is converted
along the judgmental equation `f(t) ≡ a(t)` on the small shape.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {X : Ty S (n+1) m} {Y : Ty S (n+1) (m+1)}
  {a b : Tm S (n+1) m} {f u p : Tm S n m}

def Ty.extSigma (φ ψ : Shape I) (X : Ty S (n+1) m) (Y : Ty S (n+1) (m+1))
    (a b : Tm S (n+1) m) : Ty S n m :=
  .ext φ ψ (.sigma X Y) (.pair a b)

/-- The fiber of the sum on the right, in context Γ, f : Ext X a. -/
def Ty.sectionFiber (φ ψ : Shape I) (Y : Ty S (n+1) (m+1)) (b : Tm S (n+1) m) :
    Ty S n (m+1) :=
  .ext φ ψ ((Y.sub (TSub.lift TSub.shift)).sub (TSub.one (Tm.var 0).openSection))
    (b.sub TSub.shift)

def Ty.sigmaExt (φ ψ : Shape I) (X : Ty S (n+1) m) (Y : Ty S (n+1) (m+1))
    (a b : Tm S (n+1) m) : Ty S n m :=
  .sigma (.ext φ ψ X a) (.sectionFiber φ ψ Y b)

theorem Ty.sectionFiber_inst (φ ψ : Shape I) (Y : Ty S (n+1) (m+1))
    (b : Tm S (n+1) m) (f : Tm S n m) :
    (sectionFiber φ ψ Y b).sub (TSub.one f) =
      .ext φ ψ (Y.sub (TSub.one f.openSection)) b := by
  simp only [sectionFiber, sub, inst_sub, TSub.ps_one]
  rw [sub_comp Y, TSub.lift_comp, Tm.sub_comp]
  change Ty.ext φ ψ ((Y.sub (TSub.lift Tm.var)).sub (TSub.one f.openSection))
    (b.sub Tm.var) = _
  rw [TSub.lift_id, sub_id, Tm.sub_id]

theorem Ty.sigmaExt_sub (φ ψ : Shape I) (X : Ty S (n+1) m) (Y : Ty S (n+1) (m+1))
    (a b : Tm S (n+1) m) (σ : TSub S n m l) :
    (sigmaExt φ ψ X Y a b).sub σ =
      sigmaExt φ ψ (X.sub (TSub.ps .weaken σ)) (Y.sub (TSub.lift (TSub.ps .weaken σ)))
        (a.sub (TSub.ps .weaken σ)) (b.sub (TSub.ps .weaken σ)) := by
  simp only [sigmaExt, sectionFiber, sub, inst_sub, TSub.ps_lift, Tm.shift_sub]
  simp only [sub_comp, TSub.lift_comp, TSub.shift_lift]
  rfl

def Tm.firstSection (ψ : Shape I) (u : Tm S n m) : Tm S n m :=
  .extLam ψ (.fst u.openSection)

def Tm.secondSection (ψ : Shape I) (u : Tm S n m) : Tm S n m :=
  .extLam ψ (.snd u.openSection)

def Tm.toSigma (ψ : Shape I) (u : Tm S n m) : Tm S n m :=
  .pair (u.firstSection ψ) (u.secondSection ψ)

def Tm.pairSection (ψ : Shape I) (p : Tm S n m) : Tm S n m :=
  .extLam ψ (.pair p.fst.openSection p.snd.openSection)

def Tm.toSigmaMap (ψ : Shape I) : Tm S n m := .lam ((Tm.var 0).toSigma ψ)
def Tm.pairSectionMap (ψ : Shape I) : Tm S n m := .lam ((Tm.var 0).pairSection ψ)

theorem Tm.toSigma_sub (ψ : Shape I) (u : Tm S n m) (σ : TSub S n m l) :
    (u.toSigma ψ).sub σ = (u.sub σ).toSigma ψ := by
  simp only [toSigma, firstSection, secondSection, sub, openSection_sub]

theorem Tm.pairSection_sub (ψ : Shape I) (p : Tm S n m) (σ : TSub S n m l) :
    (p.pairSection ψ).sub σ = (p.sub σ).pairSection ψ := by
  simp only [pairSection, sub, openSection_sub]

/-- Project a comparison to an explicit pair. The second equation is
stated in the fiber over the given first component, after conversion. -/
def Derivation.projectionsEq {A : Ty S n m} {P : Ty S n (m+1)} {x y : Tm S n m}
    (e : TmEq B Γ p (.pair x y) (.sigma A P)) (d : HasType B Γ x A)
    (c : HasType B Γ y (P.sub (TSub.one x))) :
    TmEq B Γ p.fst x A × TmEq B Γ p.snd y (P.sub (TSub.one x)) :=
  let r := e.regular.out.1.openSigma.2
  let t := (Derivation.fstEq e).trans (.fstBeta d.regular.out r d c)
  ⟨t, .trans (.eqConv e.sndCongr (r.fiberEq t)) (.sndBetaOf r d c)⟩

/-- Formation and typing premises of RS v5 Thm. 4.3. -/
structure PairExtension (B : Base T n) (Γ : Ctx S n m) {I : Cube S} (φ ψ : Shape I)
    (X : Ty S (n+1) m) (Y : Ty S (n+1) (m+1)) (a b : Tm S (n+1) m)
    extends ExtensionData B Γ φ ψ X a where
  dependent : IsType (B.over ψ) ((Γ.ps .weaken).snoc X) Y
  second : HasType (B.over φ) (Γ.ps .weaken) b (Y.sub (TSub.one a))

/-- Instantiating the codomain at the first projection gives the family
`Y(t, p.1(t))` of the second section. -/
def Derivation.sndSection (v : HasType B Γ p (.sigmaExt φ ψ X Y a b)) :
    HasType B Γ p.snd (.ext φ ψ (Y.sub (TSub.one p.fst.openSection)) b) := by
  rw [← Ty.sectionFiber_inst]
  exact .snd v

namespace PairExtension

variable (h : PairExtension B Γ φ ψ X Y a b) {W : Ty S n m}

include h

def onBoundary : IsType (B.over φ) ((Γ.ps .weaken).snoc X) Y :=
  h.dependent.restrict h.ctx.wf h.inclusion

def leftData : ExtensionData B Γ φ ψ (.sigma X Y) (.pair a b) :=
  ⟨h.inclusion, h.ctx, .sigmaF h.family h.dependent,
    .pair h.boundary.regular.out h.onBoundary h.boundary h.second⟩

def left : IsType B Γ (.extSigma φ ψ X Y a b) := h.leftData.form

def weaken (w : WFContext B (Γ.snoc W)) :
    PairExtension B (Γ.snoc W) φ ψ (X.sub TSub.shift) (Y.sub (TSub.lift TSub.shift))
      (a.sub TSub.shift) (b.sub TSub.shift) := by
  have t := h.second.weaken (w.rebase (.enter h.ctx.wf φ))
  simp only [Judgment.sub, Ty.inst_sub] at t
  exact ⟨(h.form.weaken w).openExt, (h.left.weaken w).openExt.family.openSigma.2, t⟩

/-- The prescribed second component is over a(t). Boundary computation
for the possibly neutral section f puts it in the required fiber. -/
def secondData (v : HasType B Γ f (.ext φ ψ X a)) :
    ExtensionData B Γ φ ψ (Y.sub (TSub.one f.openSection)) b :=
  ⟨h.inclusion, h.ctx, h.dependent.instantiate v.openSection.regular.ctx v.openSection,
    .conv h.second (.tySym (h.onBoundary.fiberEq (v.openBoundary h.ctx.wf)))⟩

def fiber : IsType B (Γ.snoc (.ext φ ψ X a)) (.sectionFiber φ ψ Y b) :=
  let w := Derivation.snoc h.ctx h.form
  ((h.weaken w).secondData (.var w 0)).form

def right : IsType B Γ (.sigmaExt φ ψ X Y a b) :=
  .sigmaF h.form h.fiber

/- Project a section of pairs. The types of the second projection and its
prescribed value are converted separately on ψ and on φ. -/

def firstBoundary (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    TmEq (B.over φ) (Γ.ps .weaken) u.openSection.fst a X :=
  ((d.openBoundary h.ctx.wf).projectionsEq h.boundary h.second).1

def firstSection (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    HasType B Γ (u.firstSection ψ) (.ext φ ψ X a) :=
  h.intro (.fst d.openSection) (h.firstBoundary d)

def firstBeta (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    TmEq (B.over ψ) (Γ.ps .weaken) (u.firstSection ψ).openSection u.openSection.fst X :=
  h.openIntro (.fst d.openSection) (h.firstBoundary d)

def secondBody (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    HasType (B.over ψ) (Γ.ps .weaken) u.openSection.snd
      (Y.sub (TSub.one (u.firstSection ψ).openSection)) :=
  .conv (.snd d.openSection) (.tySym (h.dependent.fiberEq (h.firstBeta d)))

def secondBoundary (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    TmEq (B.over φ) (Γ.ps .weaken) u.openSection.snd b
      (Y.sub (TSub.one (u.firstSection ψ).openSection)) :=
  let e := ((d.openBoundary h.ctx.wf).projectionsEq h.boundary h.second).2
  .eqConv e (.tySym (h.onBoundary.fiberEq ((h.firstSection d).openBoundary h.ctx.wf)))

def secondSection (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    HasType B Γ (u.secondSection ψ)
      ((Ty.sectionFiber φ ψ Y b).sub (TSub.one (u.firstSection ψ))) := by
  rw [Ty.sectionFiber_inst]
  exact (h.secondData (h.firstSection d)).intro (h.secondBody d) (h.secondBoundary d)

def secondBeta (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    TmEq (B.over ψ) (Γ.ps .weaken) (u.secondSection ψ).openSection u.openSection.snd
      (Y.sub (TSub.one (u.firstSection ψ).openSection)) :=
  (h.secondData (h.firstSection d)).openIntro (h.secondBody d) (h.secondBoundary d)

def forward (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    HasType B Γ (u.toSigma ψ) (.sigmaExt φ ψ X Y a b) :=
  .pair h.form h.fiber (h.firstSection d) (h.secondSection d)

/- Assemble the two sections pointwise. -/

def pairBody (v : HasType B Γ p (.sigmaExt φ ψ X Y a b)) :
    HasType (B.over ψ) (Γ.ps .weaken) (.pair p.fst.openSection p.snd.openSection)
      (.sigma X Y) :=
  .pair h.family h.dependent (Derivation.fst v).openSection v.sndSection.openSection

def pairBoundary (v : HasType B Γ p (.sigmaExt φ ψ X Y a b)) :
    TmEq (B.over φ) (Γ.ps .weaken) (.pair p.fst.openSection p.snd.openSection)
      (.pair a b) (.sigma X Y) :=
  h.onBoundary.pairCongr ((Derivation.fst v).openBoundary h.ctx.wf)
    (v.sndSection.openBoundary h.ctx.wf)

def backward (v : HasType B Γ p (.sigmaExt φ ψ X Y a b)) :
    HasType B Γ (p.pairSection ψ) (.extSigma φ ψ X Y a b) :=
  h.leftData.intro (h.pairBody v) (h.pairBoundary v)

def pairBeta (v : HasType B Γ p (.sigmaExt φ ψ X Y a b)) :
    TmEq (B.over ψ) (Γ.ps .weaken) (p.pairSection ψ).openSection
      (.pair p.fst.openSection p.snd.openSection) (.sigma X Y) :=
  h.leftData.openIntro (h.pairBody v) (h.pairBoundary v)

/-- Both projection computations are used before Σ-η and extension-η.
The first one also changes the fiber of the second computation. -/
def backwardForward (d : HasType B Γ u (.extSigma φ ψ X Y a b)) :
    TmEq B Γ ((u.toSigma ψ).pairSection ψ) u (.extSigma φ ψ X Y a b) := by
  let f := h.firstSection d
  let g := h.secondSection d
  let x := (Derivation.fstBeta h.form h.fiber f g).openEq
  have e := Derivation.sndBetaOf h.fiber f g
  rw [Ty.sectionFiber_inst] at e
  let y := e.openEq.trans (h.secondBeta d)
  let q := h.dependent.pairCongr (x.trans (h.firstBeta d))
    (.eqConv y (.tySym (h.dependent.fiberEq x)))
  let r := q.trans (.sym (.sigmaEta d.openSection))
  exact .trans (h.leftData.congr r (h.pairBoundary (h.forward d))) (.sym (.extEta d))

/-- Compare the original fields to the reconstructed fields, so the
second comparison is in the fiber over the original first section. -/
def forwardBackward (v : HasType B Γ p (.sigmaExt φ ψ X Y a b)) :
    TmEq B Γ ((p.pairSection ψ).toSigma ψ) p (.sigmaExt φ ψ X Y a b) := by
  let f := Derivation.fst v
  let g := v.sndSection
  let e := (h.pairBeta v).projectionsEq f.openSection g.openSection
  let x := (Derivation.extEta f).trans (h.congr (.sym e.1) (f.openBoundary h.ctx.wf))
  let r := (h.secondData f).congr (.sym e.2) (g.openBoundary h.ctx.wf)
  have y := (Derivation.extEta g).trans r
  rw [← Ty.sectionFiber_inst] at y
  exact .sym (.trans (.sigmaEta v) (h.fiber.pairCongr x y))

/-- RS v5, Theorem 4.3 (p. 21), as maps in the object language with
both judgmental inverse equations. -/
def iso : JudgmentalIso B Γ (.extSigma φ ψ X Y a b) (.sigmaExt φ ψ X Y a b)
    (.toSigmaMap ψ) (.pairSectionMap ψ) := by
  let w := Derivation.snoc h.ctx h.left
  let v := Derivation.snoc h.ctx h.right
  have x : HasType B _ (.var 0) ((Ty.extSigma φ ψ X Y a b).sub TSub.shift) := .var w 0
  have y : HasType B _ (.var 0) ((Ty.sigmaExt φ ψ X Y a b).sub TSub.shift) := .var v 0
  rw [Ty.sigmaExt_sub] at y
  refine JudgmentalIso.ofBodies ?_ ?_ ?_ ?_
  · rw [Ty.sigmaExt_sub]
    exact (h.weaken w).forward x
  · exact (h.weaken v).backward y
  · rw [Tm.pairSection_sub]
    exact (h.weaken w).backwardForward x
  · rw [Tm.toSigma_sub, Ty.sigmaExt_sub]
    exact (h.weaken v).forwardBackward y

end PairExtension

end RSTT.Ordinary
