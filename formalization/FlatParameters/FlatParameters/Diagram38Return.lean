import FlatParameters.Diagram38Branch
import FlatParameters.FamilyEndpoints

/-! Evaluate the reverse map after identifying the family. The
comparison uses the entire path in the name fiber before applying ♭. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Reverse
open TT LICS.Mode
open RelativeGluing (Product Glue productTyped glueTyped sub_Product sub_Glue)
open Categories (four names)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
variable {Γ Δ : Env} {x q c a p z : Expr}

def weaken (z : Expr) := sub (lift (Expr.var ∘ Nat.succ)) z

theorem weakSub (Γ : Env) (μ : Mode) (a : Expr) :
    SubOK Γ (Γ.snoc μ a) (Expr.var ∘ Nat.succ) := by
  intro k b ρ h
  rw [← wk_subst]
  exact .var (Env.entry_lock.mpr (by simpa using
    (Env.entry_succ.mpr ⟨b,h,rfl⟩ : (Γ.snoc μ a).Entry (k+1) ρ (b.wk 0))))

theorem wk_branch (hz : Branch Γ x z) (a : Expr) (μ : Mode := plain) :
    Branch (Γ.snoc μ a) (x.wk 0) (weaken z) := by
  rw [wk_subst]
  exact substitute hz (weakSub Γ μ a)

theorem wk_functor (x z : Expr) :
    (functor x z).wk 0 = functor (x.wk 0) (weaken z) := by
  rw [wk_subst,sub_functor,wk_subst]
  rfl

theorem cancel (z : Expr) : Expr.subst 0 (.var 0) (weaken z) = z := by
  rw [weaken,← sub_replace,sub_sub]
  have k : sub (replaceAt 0 (.var 0)) ∘ lift (Expr.var ∘ Nat.succ) = Expr.var := by
    funext i
    cases i <;> rfl
  rw [k,sub_id]

theorem betaTop (x z : Expr) :
    Conv (FlatPi.app ((functor x z).wk 0) (.var 0)) (.one .introFlat (.one .fst z)) := by
  rw [wk_functor]
  have h := beta (x.wk 0) (weaken z) (.var 0)
  rw [cancel] at h
  exact h

theorem returnAt {r : Expr} (hx : Judges (Γ.lock flat) x (.univ 1)) (hz : Branch Γ x z)
    (hq : Judges (Γ.lock flat) q (target x))
    (ha : Judges (Γ.lock flat) a ((Product x).fn (.univ 0)))
    (hr : Judges (Γ.lock flat) r (names (Product x) a))
    (hp : Judges (Γ.lock flat) p (.two .ident a (glued x q))) :
    ∃ k, Judges Γ k (.two .ident (FlatPi.app (functor x z) q) (.one .introFlat (.one .fst r))) := by
  have h := productTyped hx
  have t := gluedTyped hx hq
  have u := (h.fn (Judges.typeU 0)).reverse ha t hp
  obtain ⟨k,d⟩ := FamilyPaths.flatCodes (Nat.le_refl 1) h t ha (evaluateAt hz hq) hr u
  have f := (functorTyped hx hz).applyFn (.introFlat hq)
  exact ⟨k,d.conv (.ident (.flat (h.fn (Categories.categoryTyped _))) f (.introFlat hr.fst))
    (.two (beta _ _ _).symm (.refl _))⟩

end RSTT.FlatParameters.Derivation.Diagram38.Reverse
