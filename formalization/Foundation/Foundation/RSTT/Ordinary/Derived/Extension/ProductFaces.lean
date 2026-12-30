import Foundation.RSTT.Ordinary.Derived.Extension.ProductOrder

/-!
# The two faces of a pushout product

The boundary is fixed as a union in one specified order. Its cover
can be used in either order by disjunction elimination.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {o : ProductOrder I J K} {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f g : Tm S n m}

def pushoutProduct (φ ψ : Shape I) (χ ζ : Shape J) : Shape (.prod I J) :=
  (φ.product ζ).union (ψ.product χ)

/-- Data required for currying in either order. -/
structure ProductExtension (B : Base T n) (Γ : Ctx S n m) (o : ProductOrder I J K)
    (φ ψ : Shape I) (χ ζ : Shape J) (δ : Shape K) (X : Ty S (n+1) m) (a : Tm S (n+1) m)
    extends ExtensionData B Γ δ (o.rect ψ ζ) X a where
  first : Shape.Inclusion T φ ψ
  second : Shape.Inclusion T χ ζ
  side : Shape.Inclusion T (o.rect φ ζ) δ
  base : Shape.Inclusion T (o.rect ψ χ) δ
  cover : Shape.Inclusion T δ ((o.rect φ ζ).union (o.rect ψ χ))

namespace ProductExtension

def direct (j : Shape.Inclusion T φ ψ) (k : Shape.Inclusion T χ ζ)
    (w : WFContext B Γ) (c : IsType (B.over (ψ.product ζ)) (Γ.ps .weaken) X)
    (u : HasType (B.over (pushoutProduct φ ψ χ ζ)) (Γ.ps .weaken) a X) :
    ProductExtension B Γ .direct φ ψ χ ζ (pushoutProduct φ ψ χ ζ) X a :=
  ⟨⟨.fromUnion (j.product (.refl ζ)) ((Shape.Inclusion.refl ψ).product k), w, c, u⟩,
    j, k, .unionLeft _ _, .unionRight _ _, .refl _⟩

def reverse (j : Shape.Inclusion T φ ψ) (k : Shape.Inclusion T χ ζ)
    (w : WFContext B Γ) (c : IsType (B.over (ψ.product ζ)) (Γ.ps .weaken) X)
    (u : HasType (B.over (pushoutProduct φ ψ χ ζ)) (Γ.ps .weaken) a X) :
    ProductExtension B Γ .reverse χ ζ φ ψ (pushoutProduct φ ψ χ ζ) X a :=
  ⟨(direct j k w c u).toExtensionData, k, j, .unionRight _ _, .unionLeft _ _,
    .fromUnion (.unionRight _ _) (.unionLeft _ _)⟩

variable (h : ProductExtension B Γ o φ ψ χ ζ δ X a)

def pair {θ : Shape I} {ν : Shape J} {z : Judgment S (n+1) m}
    (d : Derivation (B.over (o.rect θ ν)) (Γ.ps .weaken) z) (w : WF B.cube B.faces) :
    Derivation ((B.over θ).over ν) ((Γ.ps .weaken).ps .weaken) (z.ps o.pairSub) := by
  have r := d.rebase (o.pairMap w θ ν)
  rw [Ctx.ps_comp] at r
  rw [Ctx.ps_comp]
  exact r

def project {θ : Shape I} {ν : Shape J} {z : Judgment S (n+2) m}
    (d : Derivation ((B.over θ).over ν) ((Γ.ps .weaken).ps .weaken) z)
    (w : WF B.cube B.faces) (o : ProductOrder I J K) :
    Derivation (B.over (o.rect θ ν)) (Γ.ps .weaken) (z.ps o.projSub) := by
  have r := d.rebase (o.projMap w θ ν)
  rw [Ctx.ps_comp, Ctx.ps_comp] at r
  exact r

def innerTy (o : ProductOrder I J K) (χ ζ : Shape J) (X : Ty S (n+1) m) (a : Tm S (n+1) m) :
    Ty S (n+1) m := .ext χ ζ (X.ps o.pairSub) (a.ps o.pairSub)

def iterated (o : ProductOrder I J K) (φ ψ : Shape I) (χ ζ : Shape J)
    (X : Ty S (n+1) m) (a : Tm S (n+1) m) : Ty S n m :=
  .ext φ ψ (innerTy o χ ζ X a) (.extLam ζ (a.ps o.pairSub))

def curry (o : ProductOrder I J K) (ψ : Shape I) (ζ : Shape J) (f : Tm S n m) : Tm S n m :=
  .extLam ψ (.extLam ζ (f.openSection.ps o.pairSub))

def uncurry (o : ProductOrder I J K) (ψ : Shape I) (ζ : Shape J) (g : Tm S n m) : Tm S n m :=
  .extLam (o.rect ψ ζ) (g.openSection.openSection.ps o.projSub)

include h

def innerData : ExtensionData (B.over ψ) (Γ.ps .weaken) χ ζ (X.ps o.pairSub) (a.ps o.pairSub) :=
  ⟨h.second, h.ctx.rebase (.enter h.ctx.wf ψ), pair h.family h.ctx.wf,
    pair (h.boundary.restrict h.ctx.wf h.base) h.ctx.wf⟩

def sideData : ExtensionData (B.over φ) (Γ.ps .weaken) χ ζ (X.ps o.pairSub) (a.ps o.pairSub) :=
  ((h.innerData.form.restrict h.ctx.wf h.first) : IsType _ _ (innerTy o χ ζ X a)).openExt

def outerData : ExtensionData B Γ φ ψ (innerTy o χ ζ X a) (.extLam ζ (a.ps o.pairSub)) :=
  ⟨h.first, h.ctx, h.innerData.form, h.sideData.intro
    (pair (h.boundary.restrict h.ctx.wf h.side) h.ctx.wf) (.refl h.sideData.boundary)⟩

def innerBoundary (u : HasType B Γ f (.ext δ (o.rect ψ ζ) X a)) :
    TmEq ((B.over ψ).over χ) ((Γ.ps .weaken).ps .weaken)
      (f.openSection.ps o.pairSub) (a.ps o.pairSub) (X.ps o.pairSub) :=
  pair ((u.openBoundary h.ctx.wf).restrict h.ctx.wf h.base) h.ctx.wf

def outerBoundary (u : HasType B Γ f (.ext δ (o.rect ψ ζ) X a)) :
    TmEq (B.over φ) (Γ.ps .weaken) (.extLam ζ (f.openSection.ps o.pairSub))
      (.extLam ζ (a.ps o.pairSub)) (innerTy o χ ζ X a) :=
  let e := pair ((u.openBoundary h.ctx.wf).restrict h.ctx.wf h.side) h.ctx.wf
  h.sideData.congr e (e.restrict h.sideData.ctx.wf h.second)

def forward (u : HasType B Γ f (.ext δ (o.rect ψ ζ) X a)) :
    HasType B Γ (curry o ψ ζ f) (iterated o φ ψ χ ζ X a) :=
  h.outerData.intro (h.innerData.intro (pair u.openSection h.ctx.wf) (h.innerBoundary u))
    (h.outerBoundary u)

def openCurry (u : HasType B Γ f (.ext δ (o.rect ψ ζ) X a)) :
    TmEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken)
      (curry o ψ ζ f).openSection.openSection (f.openSection.ps o.pairSub) (X.ps o.pairSub) :=
  let b := pair u.openSection h.ctx.wf
  let r := h.innerBoundary u
  let d := h.outerData.openIntro (h.innerData.intro b r) (h.outerBoundary u)
  d.openEq.trans (h.innerData.openIntro b r)

def sideEq (v : HasType B Γ g (iterated o φ ψ χ ζ X a)) :
    TmEq ((B.over φ).over ζ) ((Γ.ps .weaken).ps .weaken)
      g.openSection.openSection (a.ps o.pairSub) (X.ps o.pairSub) :=
  (v.openBoundary h.ctx.wf).openEq.trans (h.sideData.openIntro
    (pair (h.boundary.restrict h.ctx.wf h.side) h.ctx.wf) (.refl h.sideData.boundary))

end ProductExtension
end RSTT.Ordinary
