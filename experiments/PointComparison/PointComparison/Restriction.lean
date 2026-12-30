import Foundation.RSTT.Models.Valuation
import Foundation.RSTT.Shape.Basic

/-!
# Restriction in the set interpretation of points and topes

Use an actual subtype for a shape. This is the extensional part of
the semantic argument, with no interpretation of the ordinary rules.
-/
namespace RSTT.Interpretation

universe u v w

variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S}
  {n : Nat} {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {I : Cube S}
  {ψ : Shape I} {s t : Point S n}

def FaceEnv (M : Interpretation S) (Ξ : CubeCtx S n) (Φ : TopeCtx S n) :=
  {ρ : M.Env n // M.Assigns Ξ ρ ∧ M.Satisfies ρ Φ}

def ShapeVal (M : Interpretation S) {I : Cube S} (ψ : Shape I) :=
  {x : Val M.Carrier // M.Sorted I x ∧ M.test (fun _ => x) ψ.pred}

def restrictPoint (ok : M.Models T) (hs : Typed Ξ s I)
    (p : Deriv T Ξ Φ (ψ.atPoint s)) (ρ : M.FaceEnv Ξ Φ) : M.ShapeVal ψ :=
  ⟨M.eval ρ.val s, ρ.property.1.typed hs,
    (M.test_subst ρ.val (fun _ => s) ψ.pred).mp (ok.sound p ρ.property.1 ρ.property.2)⟩

/-- The equality is in the function space on the restricted source. -/
theorem sameRestriction (ok : M.Models T) (hs : Typed Ξ s I) (ht : Typed Ξ t I)
    (p : Deriv T Ξ Φ (ψ.atPoint s)) (q : Deriv T Ξ Φ (ψ.atPoint t))
    (e : Deriv T Ξ Φ (.eq s t)) :
    restrictPoint (ψ := ψ) ok hs p = restrictPoint (ψ := ψ) ok ht q := by
  funext ρ
  exact Subtype.ext (ok.sound e ρ.property.1 ρ.property.2)

/-- A dependent environment and a section can be reindexed along equal
restricted maps. This uses transport, without a strictness assertion. -/
theorem sectionAlong {X : Type u} {Y : Type v} {l r : X → Y}
    (e : l = r) (Γ : (x : X) → Y → Type w)
    (F : (x : X) → (y : Y) → Γ x y → Type v)
    (a : ∀ x y γ, F x y γ) :
    let R := fun f : X → Y => ∀ x γ, F x (f x) γ
    cast (congrArg R e) (fun x γ => a x (l x) γ) = (fun x γ => a x (r x) γ) := by
  cases e
  rfl

end RSTT.Interpretation
