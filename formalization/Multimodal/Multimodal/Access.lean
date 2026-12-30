import Multimodal.Terms

/-! A scope records which suffixes of locks admit each variable.
A key changes the admissible occurrences without changing the raw index.
The proof of substitution handles the motive and branch of modal elimination
at different annotations. -/
namespace RSTT.Modal
open Tag
variable {l m n : Nat}

structure Scope (n : Nat) where
  use : Fin n → Tag → Prop
  post : ∀ i {μ ν}, Cell μ ν → use i μ → use i ν

namespace Scope
def empty : Scope 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩

def lock (Γ : Scope n) (μ : Tag) : Scope n :=
  ⟨fun i ρ => Γ.use i (μ ⋆ ρ), fun i _ _ h => Γ.post i (horiz (refl μ) h)⟩

def snoc (Γ : Scope n) (μ : Tag) : Scope (n+1) where
  use := Fin.cases (Cell μ) Γ.use
  post i := by
    cases i using Fin.cases
    · exact fun {_ _} h h' => trans h' h
    · exact Γ.post _

@[simp] theorem lock_id (Γ : Scope n) : Γ.lock plain = Γ := rfl
theorem lock_lock (Γ : Scope n) (μ ν) : (Γ.lock μ).lock ν = Γ.lock (μ ⋆ ν) := by
  unfold lock; simp only [assoc]
end Scope

def Emb (Γ : Scope n) (Δ : Scope m) (r : Ren m n) :=
  ∀ i ρ, Δ.use i ρ → Γ.use (r i) ρ

variable {Γ : Scope n} {Δ : Scope m} {Θ : Scope l}

theorem key (Γ : Scope n) {μ ν : Tag} (h : Cell μ ν) :
    Emb (Γ.lock ν) (Γ.lock μ) id :=
  fun i ρ => Γ.post i (horiz h (refl ρ))

theorem Emb.lock {r : Ren m n} (e : Emb Γ Δ r) (μ) : Emb (Γ.lock μ) (Δ.lock μ) r :=
  fun i ρ => e i (μ ⋆ ρ)

theorem Emb.up {r : Ren m n} (e : Emb Γ Δ r) (μ) :
    Emb (Γ.snoc μ) (Δ.snoc μ) (Modal.up r) := by
  intro i; cases i using Fin.cases
  · exact fun _ h => h
  · exact e _

inductive Access : {k : Nat} → Scope k → Expr k → Prop where
  | var : ∀ {k : Nat} {Γ : Scope k} {i : Fin k}, Γ.use i plain → Access Γ (.var i)
  | atom : ∀ {k : Nat} {Γ : Scope k}, Access Γ (.atom a)
  | ap : ∀ {k : Nat} {Γ : Scope k} {f x : Expr k}, Access Γ f → Access (Γ.lock μ) x → Access Γ (.ap μ f x)
  | lam : ∀ {k : Nat} {Γ : Scope k} {A : Expr k} {t : Expr (k+1)}, Access (Γ.lock μ) A → Access (Γ.snoc μ) t → Access Γ (.lam μ A t)
  | pi : ∀ {k : Nat} {Γ : Scope k} {A : Expr k} {B : Expr (k+1)}, Access (Γ.lock μ) A → Access (Γ.snoc μ) B → Access Γ (.pi μ A B)
  | box : ∀ {k : Nat} {Γ : Scope k} {A : Expr k}, Access (Γ.lock μ) A → Access Γ (.box μ A)
  | intro : ∀ {k : Nat} {Γ : Scope k} {t : Expr k}, Access (Γ.lock μ) t → Access Γ (.intro μ t)
  | letMod : ∀ {k : Nat} {Γ : Scope k} {B v : Expr (k+1)} {u : Expr k}, Access (Γ.snoc μ) B → Access (Γ.lock μ) u → Access (Γ.snoc (μ ⋆ ν)) v →
      Access Γ (.letMod μ ν B u v)

@[simp] theorem Expr.ren_id (x : Expr n) : x.ren id = x := by
  have hu {k : Nat} : up (@id (Fin k)) = id := by funext j; cases j using Fin.cases <;> rfl
  induction x <;> simp_all only [Expr.ren,id_eq]

theorem Access.ren {t : Expr m} {r : Ren m n} (ht : Access Δ t) (e : Emb Γ Δ r) :
    Access Γ (t.ren r) := by
  induction ht generalizing n <;> simp only [Expr.ren]
  · exact .var (e _ _ ‹_›)
  · exact .atom
  · exact .ap (by solve_by_elim) (by solve_by_elim [Emb.lock])
  · exact .lam (by solve_by_elim [Emb.lock]) (by solve_by_elim [Emb.up])
  · exact .pi (by solve_by_elim [Emb.lock]) (by solve_by_elim [Emb.up])
  · exact .box (by solve_by_elim [Emb.lock])
  · exact .intro (by solve_by_elim [Emb.lock])
  · exact .letMod (by solve_by_elim [Emb.up]) (by solve_by_elim [Emb.lock])
      (by solve_by_elim [Emb.up])

def Admits (Γ : Scope n) (Δ : Scope m) (s : Subst m n) :=
  ∀ i ρ, Δ.use i ρ → Access (Γ.lock ρ) (s i)

namespace Admits
variable {s : Subst m n}

theorem ofRen {r : Ren m n} (e : Emb Γ Δ r) : Admits Γ Δ (Expr.var ∘ r) := by
  intro i ρ h; apply Access.var
  change Γ.use _ (ρ ⋆ plain)
  rw [right]; exact e i ρ h

theorem lock (e : Admits Γ Δ s) (μ) : Admits (Γ.lock μ) (Δ.lock μ) s := by
  intro i ρ h; rw [Scope.lock_lock]; exact e i _ h

theorem pair (e : Admits Γ Δ s) {μ x} (hx : Access (Γ.lock μ) x) :
    Admits Γ (Δ.snoc μ) (Fin.cases x s) := by
  intro i ρ
  cases i using Fin.cases
  · intro h
    have t : Access (Γ.lock ρ) (x.ren id) := hx.ren (key Γ h)
    rw [Expr.ren_id] at t; exact t
  · exact fun h => e _ _ h

theorem lift (e : Admits Γ Δ s) (μ) : Admits (Γ.snoc μ) (Δ.snoc μ) (Modal.lift s) := by
  apply pair (s := fun i => (s i).ren Fin.succ)
  · exact fun i ρ h => (e i ρ h).ren (r := Fin.succ) (fun _ _ a => a)
  · apply Access.var
    change Cell μ (μ ⋆ plain)
    rw [right]; exact refl _

end Admits

theorem Access.sub {t : Expr m} {s : Subst m n} (ht : Access Δ t) (e : Admits Γ Δ s) :
    Access Γ (t.sub s) := by
  induction ht generalizing n <;> simp only [Expr.sub]
  · exact e _ plain ‹_›
  · exact .atom
  · exact .ap (by solve_by_elim) (by solve_by_elim [Admits.lock])
  · exact .lam (by solve_by_elim [Admits.lock]) (by solve_by_elim [Admits.lift])
  · exact .pi (by solve_by_elim [Admits.lock]) (by solve_by_elim [Admits.lift])
  · exact .box (by solve_by_elim [Admits.lock])
  · exact .intro (by solve_by_elim [Admits.lock])
  · exact .letMod (by solve_by_elim [Admits.lift]) (by solve_by_elim [Admits.lock])
      (by solve_by_elim [Admits.lift])

theorem Admits.comp {s : Subst m n} {r : Subst l m} (e : Admits Γ Δ s) (d : Admits Δ Θ r) :
    Admits Γ Θ (fun i => (r i).sub s) := fun i ρ h => (d i ρ h).sub (e.lock ρ)

theorem introduced {μ ν : Tag} (c : Cell μ ν) :
    Access ((Γ.snoc μ).lock ν) (.var 0) := by
  apply Access.var
  change Cell μ (ν ⋆ plain)
  rwa [right]

theorem inaccessible : ¬ Access ((Γ.snoc plain).lock flat) (.var 0) := by
  intro h; cases h with | var e => exact e

end RSTT.Modal
