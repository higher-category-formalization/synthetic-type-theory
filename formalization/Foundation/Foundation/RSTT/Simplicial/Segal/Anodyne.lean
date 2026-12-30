import Foundation.RSTT.Simplicial.Segal.Products
import Foundation.RSTT.Simplicial.Segal.Triangles
import Foundation.RSTT.Ordinary.Derived.Extension.Product
import Foundation.RSTT.Ordinary.Derived.Identity.Converse

/-!
# Inner anodyne inclusions (RS 5.19–5.20)

The quantification over types is schematic. A contraction always lives
in the object language. The pushout product has a version taking only
one relative extensionality witness and a version binding that witness.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {I J K : Cube sig} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {A : Ty sig n m} {a : Tm sig (n+1) m}

/-- Definition 5.19 in all open contexts. A boundary is an open term
on the smaller shape, equivalently the body of a shape section. -/
structure InnerAnodyne {I : Cube sig} (φ ψ : Shape I) where
  inclusion : Shape.Inclusion theory φ ψ
  contract : ∀ {entries : List (Arity sig)} {n m} {B : Base (Language.mk theory entries) n} {Γ : Ctx sig n m} {A : Ty sig n m}
    {a : Tm sig (n+1) m}, Witness B Γ (isSegal A) →
    HasType (B.over φ) (Γ.ps .weaken) a (A.ps .weaken) →
    Contr B Γ (.ext φ ψ (A.ps .weaken) a)

namespace InnerAnodyne

def horn : InnerAnodyne horn₂₁ triangle := ⟨horn₂₁InSimplex, openFilling⟩

def atSection {f : Tm sig n m} (i : InnerAnodyne φ ψ)
    (s : Witness B Γ (isSegal A)) (u : HasType B Γ f (.diagram φ A)) :
    Contr B Γ (.ext φ ψ (A.ps .weaken) f.openSection) :=
  i.contract s u.openSection

/-- Restricting the prescribed body to an equivalent small shape
requires re-abstraction. No conversion identifying the two types. -/
def relabel {θ : Shape I} {X : Ty sig (n+1) m} {f : Tm sig n m}
    (j : Shape.Inclusion theory θ φ) (d : ExtensionData B Γ θ ψ X a)
    (u : HasType B Γ f (.ext φ ψ X a)) :
    HasType B Γ (.extLam ψ f.openSection) (.ext θ ψ X a) :=
  d.intro u.openSection ((u.openBoundary d.ctx.wf).restrict d.ctx.wf j)

def relabelTwice {θ : Shape I} {X : Ty sig (n+1) m} {f : Tm sig n m}
    (j : Shape.Same theory θ φ) (d : ExtensionData B Γ θ ψ X a)
    (u : HasType B Γ f (.ext φ ψ X a)) :
    TmEq B Γ (.extLam ψ (Tm.extLam ψ f.openSection).openSection) f (.ext φ ψ X a) :=
  let q := u.regular.out.openExt
  let w := d.ctx.wf
  let e := d.openIntro u.openSection ((u.openBoundary w).restrict w j.forward)
  ((q.congr e.sym (u.openBoundary w)).sym).trans (.sym (.extEta u))

def relabelRetract {θ : Shape I} {X : Ty sig (n+1) m}
    (j : Shape.Same theory θ φ) (d : ExtensionData B Γ φ ψ X a) :
    JudgmentalRetract B Γ (.ext φ ψ X a) (.ext θ ψ X a)
      (.lam (.extLam ψ (Tm.var 0).openSection)) (.lam (.extLam ψ (Tm.var 0).openSection)) := by
  let h : ExtensionData B Γ θ ψ X a :=
    ⟨j.forward.trans d.inclusion, d.ctx, d.family, d.boundary.restrict d.ctx.wf j.forward⟩
  let l := d.form.newest
  let r := h.form.newest
  let left := (h.form.wk d.form).openExt
  let right := (d.form.wk h.form).openExt
  refine JudgmentalRetract.ofBodies (relabel j.forward left l) (relabel j.backward right r) ?_
  simp only [Tm.openSection, Tm.sub]
  exact relabelTwice j left l

def changeSource {θ : Shape I} (i : InnerAnodyne φ ψ) (j : Shape.Same theory φ θ) :
    InnerAnodyne θ ψ where
  inclusion := j.backward.trans i.inclusion
  contract := by
    intro entries n m B Γ A a s h
    let w := s.typed.regular.ctx
    let t := s.typed.regular.out.openPi.1
    let d : ExtensionData B Γ θ ψ (A.ps .weaken) a :=
      ⟨j.backward.trans i.inclusion, w, t.rebase (.enter w.wf _), h⟩
    exact (relabelRetract j d).contract (i.contract s (h.restrict w.wf j.forward))

def recursiveHorn : InnerAnodyne (Simplicial.horn 2 1) triangle :=
  horn.changeSource horn₂₁Same

variable {o : ProductOrder I J K}

open ProductExtension

/-- The single instance of 4.6 required by 5.20. The order specifies
which coordinate is the outer binder. -/
def premise (o : ProductOrder I J K) (φ ψ : Shape I) (χ ζ : Shape J)
    (A : Ty sig n m) (a : Tm sig (n+1) m) : Ty sig n m :=
  .relativeFunext φ ψ (innerTy o χ ζ (A.ps .weaken) a) (.extLam ζ (a.ps o.pairSub))

section
variable (i : InnerAnodyne χ ζ) (s : Witness B Γ (isSegal A))
  (d : ProductExtension B Γ o φ ψ χ ζ δ (A.ps .weaken) a)
include i s d

def slices : Contr (B.over ψ) (Γ.ps .weaken) (innerTy o χ ζ (A.ps .weaken) a) := by
  let w := d.ctx.wf
  have v : Witness (B.over ψ) (Γ.ps .weaken) (isSegal (A.ps .weaken)) := by
    rw [← isSegal_ps]
    exact (s.typed.rebase (.enter w ψ)).witness
  have h : (A.ps .weaken).ps o.pairSub = (A.ps .weaken).ps .weaken := by
    rw [Ty.ps_comp, Ty.ps_comp]
    rfl
  rw [innerTy, h]
  exact i.contract v (by rw [← h]; exact d.innerData.boundary)

def productAt (ax : Witness B Γ (premise o φ ψ χ ζ A a)) :
    Contr B Γ (.ext δ (o.rect ψ ζ) (A.ps .weaken) a) :=
  (JudgmentalRetract.mk d.iso.forward d.iso.backward d.iso.left).contract
    (d.outerData.contract ax (slices i s d))

/-- Internalize the exact premise, including its prescribed boundary.
This form needs no global provider of object terms. -/
def productRule :
    Witness B Γ ((premise o φ ψ χ ζ A a).arrow
      (Ty.ext δ (o.rect ψ ζ) (A.ps .weaken) a).isContr) := by
  let p := d.outerData.relativeFunext
  have h := p.newest
  rw [Ty.relativeFunext_sub] at h
  have q := s.wk p
  rw [isSegal_sub] at q
  refine Witness.lam ?_
  rw [Ty.isContr_sub, Ty.sub, ← Ty.mixed]
  refine productAt (o := o) (φ := φ) (ψ := ψ) i q ?_ ?_
  · have k := d.weaken p.extend
    rw [show (A.ps .weaken).sub TSub.shift = (A.sub TSub.shift).ps .weaken from
      (Ty.mixed A TSub.shift .weaken).symm] at k
    exact k
  · simp only [premise, innerTy, Ty.sub, Tm.sub, Tm.mixed, Ty.mixed] at h ⊢
    exact h.witness

end

/-- Local hypothesis for a fixed outer inclusion, quantified over bases
so the result can again be applied under an arbitrary shape binder. -/
def Provides (φ ψ : Shape I) :=
  ∀ {entries : List (Arity sig)} {n m} {B : Base (Language.mk theory entries) n} {Γ : Ctx sig n m} {X b},
    ExtensionData B Γ φ ψ X b → Witness B Γ (.relativeFunext φ ψ X b)

/-- RS 5.20 with the inner anodyne map on the left. -/
def pushoutLeft (i : InnerAnodyne φ ψ) (k : Shape.Inclusion theory χ ζ)
    (ax : Provides χ ζ) :
    InnerAnodyne (pushoutProduct φ ψ χ ζ) (ψ.product ζ) where
  inclusion := .fromUnion (i.inclusion.product (.refl ζ)) ((Shape.Inclusion.refl ψ).product k)
  contract := by
    intro entries n m B Γ A a s h
    let w := s.typed.regular.ctx
    let t := s.typed.regular.out.openPi.1
    let d := ProductExtension.reverse i.inclusion k w (t.rebase (.enter w.wf _)) h
    exact productAt i s d (ax d.outerData)

/-- The opposite order is convenient for Appendix A and the two
tetrahedral applications. Keep the literal order of the faces. -/
def pushoutRight (k : Shape.Inclusion theory φ ψ) (i : InnerAnodyne χ ζ)
    (ax : Provides φ ψ) :
    InnerAnodyne (pushoutProduct φ ψ χ ζ) (ψ.product ζ) where
  inclusion := .fromUnion (k.product (.refl ζ)) ((Shape.Inclusion.refl ψ).product i.inclusion)
  contract := by
    intro entries n m B Γ A a s h
    let w := s.typed.regular.ctx
    let t := s.typed.regular.out.openPi.1
    let d := ProductExtension.direct k i.inclusion w (t.rebase (.enter w.wf _)) h
    exact productAt i s d (ax d.outerData)

end InnerAnodyne
end RSTT.Simplicial.Segal
