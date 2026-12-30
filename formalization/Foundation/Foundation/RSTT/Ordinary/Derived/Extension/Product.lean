import Foundation.RSTT.Ordinary.Derived.Extension.ProductComputation

/-!
# RS v5 Theorem 4.2. Currying an extension on a product

The family and the boundary are open over the product point. Both
iterated presentations are obtained by substitution at a pair.
-/
namespace RSTT.Ordinary.ProductExtension

variable {S : Signature} {T : Language S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {o : ProductOrder I J K} {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f g : Tm S n m}

variable (h : ProductExtension B Γ o φ ψ χ ζ δ X a)

include h

def body (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    HasType (B.over (o.rect ψ ζ)) (Γ.ps .weaken) (g.openSection.openSection.ps o.projSub) X :=
  .conv (project v.openSection.openSection h.ctx.wf o) (.tySym (o.etaType h.family h.ctx.wf))

/-- Compare to the boundary at the reconstructed pair on each face
before using product η on the whole boundary. -/
def backwardBoundary (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    TmEq (B.over δ) (Γ.ps .weaken) (g.openSection.openSection.ps o.projSub) a X := by
  let w := h.ctx.wf
  let u := includeMember h.cover (.var 0) (genericMember (B := B) w δ)
  let l := project (h.sideEq v) w o
  let r := project (v.openSection.openBoundary h.innerData.ctx.wf) w o
  let e := o.etaType h.boundary.regular.out w
  let t := o.etaTerm h.boundary w
  exact .trans (.localEq u ((h.body v).restrict w h.inclusion) t.regular.out.2.2
    (.eqConv (overBranch δ w l) (.tySym (e.addHyp h.boundary.regular.ctx (leftForm u))))
    (.eqConv (overBranch δ w r) (.tySym (e.addHyp h.boundary.regular.ctx (rightForm u))))) (.sym t)

def backward (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    HasType B Γ (uncurry o ψ ζ g) (.ext δ (o.rect ψ ζ) X a) :=
  h.intro (h.body v) (h.backwardBoundary v)

def backwardForward (u : HasType B Γ f (.ext δ (o.rect ψ ζ) X a)) :
    TmEq B Γ (uncurry o ψ ζ (curry o ψ ζ f)) f (.ext δ (o.rect ψ ζ) X a) :=
  let w := h.ctx.wf
  let l := project (h.openCurry u) w o
  let r := o.etaTerm u.openSection w
  let e := Derivation.trans (.eqConv l (.tySym (o.etaType h.family w))) (.sym r)
  .trans (h.congr e (h.backwardBoundary (h.forward u))) (.sym (.extEta u))

def forwardBackward (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    TmEq B Γ (curry o ψ ζ (uncurry o ψ ζ g)) g (iterated o φ ψ χ ζ X a) :=
  let w := h.ctx.wf
  let u := h.backward v
  let l := pair (h.openIntro (h.body v) (h.backwardBoundary v)) w
  let r := o.betaTerm v.openSection.openSection w
  let e := Derivation.trans l (.sym r)
  let t := (h.innerData.congr e (h.innerBoundary u)).trans (.sym (.extEta v.openSection))
  .trans (h.outerData.congr t (h.outerBoundary u)) (.sym (.extEta v))

def weaken {W : Ty S n m} (w : WFContext B (Γ.snoc W)) :
    ProductExtension B (Γ.snoc W) o φ ψ χ ζ δ (X.sub TSub.shift) (a.sub TSub.shift) :=
  ⟨(h.form.weaken w).openExt, h.first, h.second, h.side, h.base, h.cover⟩

omit h in
theorem iterated_shift (o : ProductOrder I J K) (φ ψ : Shape I) (χ ζ : Shape J)
    (X : Ty S (n+1) m) (a : Tm S (n+1) m) :
    (iterated o φ ψ χ ζ X a).sub TSub.shift =
      iterated o φ ψ χ ζ (X.sub TSub.shift) (a.sub TSub.shift) := by
  simp only [iterated, innerTy, Ty.sub, Tm.sub, Ty.mixed, Tm.mixed]
  rfl

omit h in
theorem curry_sub (o : ProductOrder I J K) (ψ : Shape I) (ζ : Shape J)
    (f : Tm S n m) (σ : TSub S n m k) :
    (curry o ψ ζ f).sub σ = curry o ψ ζ (f.sub σ) := by
  simp only [curry, Tm.sub, ← Tm.openSection_sub, Tm.mixed, TSub.ps_ps]
  rfl

omit h in
theorem uncurry_sub (o : ProductOrder I J K) (ψ : Shape I) (ζ : Shape J)
    (g : Tm S n m) (σ : TSub S n m k) :
    (uncurry o ψ ζ g).sub σ = uncurry o ψ ζ (g.sub σ) := by
  simp only [uncurry, Tm.sub, ← Tm.openSection_sub, Tm.mixed, TSub.ps_ps]
  rfl

/-- The center of Theorem 4.2 maps to either side. -/
def iso : JudgmentalIso B Γ (.ext δ (o.rect ψ ζ) X a) (iterated o φ ψ χ ζ X a)
    (.lam (curry o ψ ζ (.var 0))) (.lam (uncurry o ψ ζ (.var 0))) := by
  let l := Derivation.snoc h.ctx h.form
  let r := Derivation.snoc h.ctx h.outerData.form
  let u := Derivation.var l 0
  have v : HasType B _ (.var 0) ((iterated o φ ψ χ ζ X a).sub TSub.shift) := .var r 0
  rw [iterated_shift] at v
  refine JudgmentalIso.ofBodies ?_ ((h.weaken r).backward v) ?_ ?_
  · rw [iterated_shift]
    exact (h.weaken l).forward u
  · rw [uncurry_sub]
    exact (h.weaken l).backwardForward u
  · rw [curry_sub, iterated_shift]
    exact (h.weaken r).forwardBackward v

omit h in
/-- RS v5, Theorem 4.2, with a single product boundary for both orders. -/
def both (j : Shape.Inclusion T φ ψ) (k : Shape.Inclusion T χ ζ)
    (w : WFContext B Γ) (c : IsType (B.over (ψ.product ζ)) (Γ.ps .weaken) X)
    (u : HasType (B.over (pushoutProduct φ ψ χ ζ)) (Γ.ps .weaken) a X) :
    JudgmentalIso B Γ (.ext (pushoutProduct φ ψ χ ζ) (ψ.product ζ) X a)
      (iterated .direct φ ψ χ ζ X a)
      (.lam (curry .direct ψ ζ (.var 0))) (.lam (uncurry .direct ψ ζ (.var 0))) ×
    JudgmentalIso B Γ (.ext (pushoutProduct φ ψ χ ζ) (ψ.product ζ) X a)
      (iterated .reverse χ ζ φ ψ X a)
      (.lam (curry .reverse ζ ψ (.var 0))) (.lam (uncurry .reverse ζ ψ (.var 0))) :=
  ⟨(direct j k w c u).iso, (reverse j k w c u).iso⟩

end RSTT.Ordinary.ProductExtension
