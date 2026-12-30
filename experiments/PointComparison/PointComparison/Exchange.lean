import Foundation.RSTT.Displayed.Derived.Extension.ProductFaces

/-! Direct exchange of the outer types in RS 4.2 in A. -/
namespace RSTT.Displayed

variable {S : Signature} {T : Theory S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {Y : Ty S (n+2) m} {b d : Tm S (n+2) m} {f g : Tm S n m}

-- The exchange of independent hypotheses from the later PointBinder file.
def BaseMap.swapShapes (w : WF B.cube B.faces) (φ : Shape I) (ψ : Shape J) :
    BaseMap ((B.over φ).over ψ) ((B.over ψ).over φ) (.ofRen Ren.exchange) := by
  let h := BaseMap.swapOver (B := B) w I ψ
  let v := (BaseMap.enter (B := B.over ψ) (BaseMap.enter (B := B) w ψ).wf φ).wf
  refine ⟨h.typed, v, ?_⟩
  intro p i
  cases i with
  | here =>
    have q := bySlot (T := T) v (.there .here)
    rw [Shape.atPoint_subst] at q ⊢
    exact q
  | there i =>
    cases i with
    | here =>
      rw [Tope.subst_comp, Shape.atPoint_subst]
      exact bySlot v .here
    | there i => exact (h.faces p (.there i)).weaken v.head

structure Grid (B : Base T n) (Γ : Ctx S n m) (φ ψ : Shape I) (χ ζ : Shape J)
    (Y : Ty S (n+2) m) (b : Tm S (n+2) m) where
  first : Shape.Inclusion T φ ψ
  second : Shape.Inclusion T χ ζ
  ctx : WFContext B Γ
  family : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) Y
  side : HasType ((B.over φ).over ζ) ((Γ.ps .weaken).ps .weaken) b Y
  base : HasType ((B.over ψ).over χ) ((Γ.ps .weaken).ps .weaken) b Y

namespace Grid

abbrev σ : PSub S (n+2) (n+2) := .ofRen Ren.exchange

theorem involution : PSub.comp (σ (S := S) (n := n)) σ = Point.var := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

def swap {z : Judgment S (n+2) m} (w : WF B.cube B.faces)
    (r : Derivation ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) z) :
    Derivation ((B.over ζ).over ψ) ((Γ.ps .weaken).ps .weaken) (z.ps σ) := by
  have a := r.rebase (.swapShapes w ψ ζ)
  rw [Ctx.ps_comp, Ctx.ps_comp] at a
  rw [Ctx.ps_comp]
  exact a

def ofProduct {o : ProductOrder I J K} {X : Ty S (n+1) m} {a : Tm S (n+1) m}
    (p : ProductExtension B Γ o φ ψ χ ζ δ X a) :
    Grid B Γ φ ψ χ ζ (X.ps o.pairSub) (a.ps o.pairSub) :=
  ⟨p.first, p.second, p.ctx, p.innerData.family,
   ProductExtension.pair (p.boundary.restrict p.ctx.wf p.side) p.ctx.wf, p.innerData.boundary⟩

def nest (φ ψ : Shape I) (χ ζ : Shape J) (Y : Ty S (n+2) m) (b : Tm S (n+2) m) :
    Ty S n m := .ext φ ψ (.ext χ ζ Y b) (.extLam ζ b)

def turn (ψ : Shape I) (ζ : Shape J) (f : Tm S n m) : Tm S n m :=
  .extLam ζ (.extLam ψ (f.openSection.openSection.ps σ))

structure Body (B : Base T n) (Γ : Ctx S n m) (φ ψ : Shape I) (χ ζ : Shape J)
    (Y : Ty S (n+2) m) (b d : Tm S (n+2) m) where
  value : HasType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) d Y
  across : TmEq ((B.over φ).over ζ) ((Γ.ps .weaken).ps .weaken) d b Y
  along : TmEq ((B.over ψ).over χ) ((Γ.ps .weaken).ps .weaken) d b Y

def Body.flip (r : Body B Γ φ ψ χ ζ Y b d) (w : WF B.cube B.faces) :
    Body B Γ χ ζ φ ψ (Y.ps σ) (b.ps σ) (d.ps σ) :=
  ⟨swap w r.value, swap w r.along, swap w r.across⟩

variable (h : Grid B Γ φ ψ χ ζ Y b)
include h

def flip : Grid B Γ χ ζ φ ψ (Y.ps σ) (b.ps σ) :=
  ⟨h.second, h.first, h.ctx, swap h.ctx.wf h.family, swap h.ctx.wf h.base, swap h.ctx.wf h.side⟩

def innerData : ExtensionData (B.over ψ) (Γ.ps .weaken) χ ζ Y b :=
  ⟨h.second, h.ctx.rebase (.enter h.ctx.wf ψ), h.family, h.base⟩

def sideData : ExtensionData (B.over φ) (Γ.ps .weaken) χ ζ Y b :=
  (h.innerData.form.restrict h.ctx.wf h.first).openExt

def outerData : ExtensionData B Γ φ ψ (.ext χ ζ Y b) (.extLam ζ b) :=
  ⟨h.first, h.ctx, h.innerData.form, h.sideData.intro h.side (.refl h.sideData.boundary)⟩

def unpack (u : HasType B Γ f (nest φ ψ χ ζ Y b)) :
    Body B Γ φ ψ χ ζ Y b f.openSection.openSection :=
  ⟨u.openSection.openSection,
   (u.openBoundary h.ctx.wf).openEq.trans (h.sideData.openIntro h.side (.refl h.sideData.boundary)),
   u.openSection.openBoundary h.innerData.ctx.wf⟩

def close (r : Body B Γ φ ψ χ ζ Y b d) :
    HasType B Γ (.extLam ψ (.extLam ζ d)) (nest φ ψ χ ζ Y b) :=
  h.outerData.intro (h.innerData.intro r.value r.along)
    (h.sideData.congr r.across (r.across.restrict h.sideData.ctx.wf h.second))

def beta (r : Body B Γ φ ψ χ ζ Y b d) :
    TmEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken)
      (Tm.extLam ψ (.extLam ζ d)).openSection.openSection d Y :=
  let e := h.sideData.congr r.across (r.across.restrict h.sideData.ctx.wf h.second)
  (h.outerData.openIntro (h.innerData.intro r.value r.along) e).openEq.trans
    (h.innerData.openIntro r.value r.along)

def forward (u : HasType B Γ f (nest φ ψ χ ζ Y b)) :
    HasType B Γ (turn ψ ζ f) (nest χ ζ φ ψ (Y.ps σ) (b.ps σ)) :=
  h.flip.close ((h.unpack u).flip h.ctx.wf)

def backward (u : HasType B Γ g (nest χ ζ φ ψ (Y.ps σ) (b.ps σ))) :
    HasType B Γ (turn ζ ψ g) (nest φ ψ χ ζ Y b) := by
  have e := h.flip.forward u
  rw [Ty.ps_comp, Tm.ps_comp, involution, Ty.ps_id, Tm.ps_id] at e
  exact e

def round (u : HasType B Γ f (nest φ ψ χ ζ Y b)) :
    TmEq B Γ (turn ζ ψ (turn ψ ζ f)) f (nest φ ψ χ ζ Y b) := by
  have e := swap h.ctx.wf (h.flip.beta ((h.unpack u).flip h.ctx.wf))
  simp only [Judgment.ps, Ty.ps_comp, Tm.ps_comp, involution, Ty.ps_id, Tm.ps_id] at e
  exact .sym (.trans (.extEta u) (h.outerData.congr
    (.trans (.extEta u.openSection) (h.innerData.congr (.sym e)
      (u.openSection.openBoundary h.innerData.ctx.wf))) (u.openBoundary h.ctx.wf)))

def reverseRound (u : HasType B Γ g (nest χ ζ φ ψ (Y.ps σ) (b.ps σ))) :
    TmEq B Γ (turn ψ ζ (turn ζ ψ g)) g (nest χ ζ φ ψ (Y.ps σ) (b.ps σ)) :=
  h.flip.round u

def weaken {W : Ty S n m} (w : WFContext B (Γ.snoc W)) :
    Grid B (Γ.snoc W) φ ψ χ ζ (Y.sub TSub.shift) (b.sub TSub.shift) := by
  let l := w.rebase (.enter w.wf φ)
  let r := w.rebase (.enter w.wf ψ)
  exact ⟨h.first, h.second, w, h.family.weaken (r.rebase (.enter r.wf ζ)),
    h.side.weaken (l.rebase (.enter l.wf ζ)), h.base.weaken (r.rebase (.enter r.wf χ))⟩

omit h in
theorem turn_sub (ψ : Shape I) (ζ : Shape J) (f : Tm S n m) (τ : TSub S n m k) :
    (turn ψ ζ f).sub τ = turn ψ ζ (f.sub τ) := by
  simp only [turn, Tm.sub, ← Tm.openSection_sub, Tm.mixed, TSub.ps_ps]
  rfl

omit h in
theorem shift_flip (φ ψ : Shape I) (χ ζ : Shape J) (Y : Ty S (n+2) m) (b : Tm S (n+2) m) :
    (nest χ ζ φ ψ (Y.ps σ) (b.ps σ)).sub TSub.shift =
      nest χ ζ φ ψ ((Y.sub TSub.shift).ps σ) ((b.sub TSub.shift).ps σ) := by
  simp only [nest, Ty.sub, Tm.sub, Ty.mixed, Tm.mixed]
  rfl

/-- The two iterated types are internally isomorphic without a product comparison. -/
def iso : JudgmentalIso B Γ (nest φ ψ χ ζ Y b) (nest χ ζ φ ψ (Y.ps σ) (b.ps σ))
    (.lam (turn ψ ζ (.var 0))) (.lam (turn ζ ψ (.var 0))) := by
  let l := Derivation.snoc h.ctx h.outerData.form
  let r := Derivation.snoc h.ctx h.flip.outerData.form
  have u : HasType B _ (.var 0) (nest φ ψ χ ζ (Y.sub TSub.shift) (b.sub TSub.shift)) :=
    .var l 0
  have v : HasType B _ (.var 0) ((nest χ ζ φ ψ (Y.ps σ) (b.ps σ)).sub TSub.shift) := .var r 0
  rw [shift_flip] at v
  refine JudgmentalIso.ofBodies ?_ ((h.weaken r).backward v) ?_ ?_
  · rw [shift_flip]
    exact (h.weaken l).forward u
  · rw [turn_sub]
    exact (h.weaken l).round u
  · rw [turn_sub, shift_flip]
    exact (h.weaken r).reverseRound v

end Grid
end RSTT.Displayed
