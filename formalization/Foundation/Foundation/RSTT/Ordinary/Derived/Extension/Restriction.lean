import Foundation.RSTT.Ordinary.Derived.Identity.Strict
import Foundation.RSTT.Ordinary.Derived.Extension.Composite

/-!
# Restriction as a projection

The map is the actual restriction, with 4.4 witnessing its comparison
to first projection. This works for dependent diagrams and arbitrary
composite inclusions.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n}
  {Γ : Ctx S n m} {Δ : Ctx S n l} {σ : TSub S n m l}
  {L A D : Ty S n m} {P : Ty S n (m+1)}
  {f i r x y a b p z : Tm S n m}

def Witness.convertContr (d : Contr B Γ L) (e : TyEq B Γ L A) : Contr B Γ A := by
  let t := e.regular.out.2
  let s := e.wk t
  let x := (d.weakenContr t).line (.conv t.newest (.tySym s))
  let ends := x.typed.regular.out.openPath.2
  exact contract (.conv d.center e) (x.convert (.pathEq s (.refl ends.1) (.refl ends.2)))

variable {I : Cube S} {φ ψ χ : Shape I} {X : Ty S (n+1) m} {c : Tm S (n+1) m}

def Tm.restriction (ψ : Shape I) : Tm S n m := .lam (.extLam ψ (Tm.var 0).openSection)

theorem Tm.restriction_sub (ψ : Shape I) (σ : TSub S n m l) :
    (restriction ψ).sub σ = restriction ψ := rfl

def CompositeExtension.projection (d : CompositeExtension B Γ φ ψ χ X c) :
    Projection B Γ (.ext φ χ X c) (.ext φ ψ X c) (.extensionFiber ψ χ X)
      (.restriction ψ) (.splitExtensionMap ψ χ) (.joinExtensionMap χ) := by
  let t := d.left.extend
  let e := d.weaken t
  let x := d.left.newest
  let r := e.forwardFirst x
  let w := e.forward x
  let b := Derivation.fstBeta e.firstData.form e.fiber r (e.forwardSecond x)
  exact ⟨d.iso, .lam d.left r,
    r.expandLam.trans (b.sym.trans (.fstEq w.expandLam.sym))⟩

end RSTT.Ordinary
