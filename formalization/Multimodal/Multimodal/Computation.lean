import Multimodal.Access

/-! Keys, typed decorations and substitution of computation witnesses.
This file only tests the variable policy. No raw β step certifies typing. -/
namespace RSTT.Modal
open Tag
variable {m n : Nat} {Γ : Scope n} {Δ : Scope m}

inductive Context : {k : Nat} → Scope k → Type where
  | nil : Context Scope.empty
  | locked {G : Scope k} : Context G → (μ : Tag) → Context (G.lock μ)
  | decl {G : Scope k} (g : Context G) (μ : Tag) (A : Expr k)
      (valid : Access (G.lock μ) A) : Context (G.snoc μ)

/-- The key is an identity tuple, with different access rights. -/
def keyMap (_Γ : Scope n) {μ ν : Tag} (_ : Cell μ ν) : Subst n n := Expr.var

theorem key_valid {μ ν} (h : Cell μ ν) :
    Admits (Γ.lock ν) (Γ.lock μ) (keyMap Γ h) := Admits.ofRen (key Γ h)

theorem key_natural {μ ν} (h : Cell μ ν) (s : Subst m n) :
    (fun i => (s i).sub (keyMap Γ h)) = fun i => (keyMap Δ h i).sub s := by
  funext i; exact Expr.sub_id _

theorem key_vertical {μ ν ρ} (h : Cell μ ν) (k : Cell ν ρ) :
    (fun i => (keyMap Γ h i).sub (keyMap Γ k)) = keyMap Γ (trans h k) := rfl

theorem key_horizontal {μ ν ρ τ} (h : Cell μ ν) (k : Cell ρ τ) :
    (fun i => (keyMap Γ h i).sub (keyMap (Γ.lock ν) k)) =
      keyMap Γ (horiz h k) := rfl

theorem Admits.single {μ : Tag} {x : Expr n} (h : Access (Γ.lock μ) x) :
    Admits Γ (Γ.snoc μ) (Modal.single x) :=
  pair (ofRen (r := id) (fun _ _ e => e)) h

inductive Step : Expr n → Expr n → Prop where
  | app : Step (.ap μ (.lam μ A t) x) (t.sub (single x))
  | modal : Step (.letMod μ ν B (.intro ν x) v) (v.sub (single x))

theorem Step.stable {v w : Expr m} (e : Step v w) (s : Subst m n) :
    Step (v.sub s) (w.sub s) := by
  cases e <;> simp only [Expr.sub,Expr.sub_single]
  · exact .app
  · exact .modal

theorem Step.preserves {v w : Expr n} (e : Step v w) (hv : Access Γ v) : Access Γ w := by
  cases e with
  | app =>
    cases hv with
    | ap hf hx => cases hf with
      | lam _ ht => exact ht.sub (.single hx)
  | modal =>
    cases hv with
    | letMod _ hu hv =>
      cases hu with
      | intro hx =>
        rw [Scope.lock_lock] at hx
        exact hv.sub (.single hx)

def branch (ν : Tag) : Subst (n+1) (n+1) :=
  Fin.cases (.intro ν (.var 0)) (fun i => .var i.succ)

theorem branch_admits (μ ν : Tag) :
    Admits (Γ.snoc (μ ⋆ ν)) (Γ.snoc μ) (branch ν) := by
  apply Admits.pair (s := fun i => .var i.succ)
  · exact Admits.ofRen (r := Fin.succ) (fun _ _ h => h)
  · apply Access.intro
    rw [Scope.lock_lock]; exact introduced (refl _)

theorem motive_beta (ν : Tag) (B : Expr (n+1)) (x : Expr n) :
    (B.sub (branch ν)).sub (single x) = B.sub (single (.intro ν x)) := by
  rw [Expr.sub_sub]; congr 1; funext i; cases i using Fin.cases <;> rfl

theorem motive_sub (ν : Tag) (B : Expr (m+1)) (s : Subst m n) :
    (B.sub (branch ν)).sub (lift s) = (B.sub (lift s)).sub (branch ν) := by
  rw [Expr.sub_sub, Expr.sub_sub]; congr 1; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [lift_succ,Expr.ren_sub]
    show (s i).ren Fin.succ = (s i).sub (Expr.var ∘ Fin.succ)
    exact (Expr.sub_id _).symm.trans (Expr.ren_sub (s i) Fin.succ Expr.var)

end RSTT.Modal
