import LICSModes.Morphisms
import LICSModes.Soundness

/-! Context maps act on environments. Soundness includes formation and
both endpoints for every typed equation over a valid context. -/
namespace RSTT.LICS.Finite
open Val Mode
variable {m n l : Nat} {Γ : Ctx n} {Δ : Ctx m} {ρ : Env n}

theorem act_id (ρ : Env n) : act Expr.var ρ = ρ := rfl

theorem act_comp (s : Subst m n) (r : Subst l m) (ρ : Env n) :
    act (fun i => (r i).sub s) ρ = act r (act s ρ) := by
  funext i; exact eval_sub (r i) s ρ

theorem act_pair (s : Subst m n) (x : Expr n) (ρ : Env n) :
    act (Fin.cases x s) ρ = push (act s ρ) (eval x ρ) := by
  funext i; cases i using Fin.cases <;> rfl

theorem morphism {s : Subst m n} (f : Morph Γ Δ s) (h : Fits Γ ρ) :
    Fits Δ (act s ρ) := by
  induction f with
  | ident => exact h
  | comp _ _ i j => rw [act_comp]; exact j (i h)
  | lock _ _ i => exact i h
  | key => exact h
  | proj =>
    intro i
    have e := h i.succ
    change _ ∈ (eval (Expr.ren Fin.succ _) _).elts at e
    rw [eval_ren] at e
    exact e
  | pair _ d i =>
    rw [act_pair]
    have e := sound d h
    rw [Holds,eval_sub] at e
    exact (i h).extend _ e

theorem sound_eq {A t u} (hΓ : Valid Γ) (d : Derives Γ (.eq t u A)) (h : Fits Γ ρ) :
    enum (eval A ρ).elts = eval A ρ ∧ eval t ρ ∈ (eval A ρ).elts ∧
      eval u ρ ∈ (eval A ρ).elts ∧ eval t ρ = eval u ρ := by
  have r := d.regular hΓ
  rw [Regular] at r
  exact ⟨sound r.1 h,sound r.2.1 h,sound r.2.2 h,sound d h⟩

theorem sound_teq {A B} (hΓ : Valid Γ) (d : Derives Γ (.teq A B)) (h : Fits Γ ρ) :
    enum (eval A ρ).elts = eval A ρ ∧ enum (eval B ρ).elts = eval B ρ ∧
      eval A ρ = eval B ρ := by
  have r := d.regular hΓ
  rw [Regular] at r
  exact ⟨sound r.1 h,sound r.2 h,sound d h⟩

theorem fits_empty : Fits .empty Fin.elim0 := fun i => Fin.elim0 i

/-- Consistency in the presence of the modal path comparison rules. -/
theorem noFalsePath (p : Expr 0) :
    ¬ Derives .empty (.tm p (.path .bit (.lit true) (.lit false))) := by
  intro d
  have e := sound d fits_empty
  simp [Holds,eval,path_mem] at e

theorem noCollapse :
    ¬ Derives .empty (.eq (.lit true) (.lit false) .bit) := by
  intro d
  have e := sound d fits_empty
  simp [Holds,eval] at e

end RSTT.LICS.Finite
