import LICSModes.Terms

/-!
A variable is specified by its type and its upward closed set of lock
suffixes. Under ν, a variable originally annotated μ is accessible after
a suffix ρ precisely when μ ≤ ν ⋆ ρ. Types are weakened on extension.
-/
namespace RSTT.LICS
open Mode
variable {l m n : Nat}

structure Ctx (n : Nat) where
  use : Fin n → Mode → Prop
  post : ∀ i {μ ν}, Cell μ ν → use i μ → use i ν
  type : Fin n → Expr n

namespace Ctx
def empty : Ctx 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, Fin.elim0⟩

def lock (Γ : Ctx n) (μ : Mode) : Ctx n :=
  ⟨fun i ρ => Γ.use i (μ ⋆ ρ), fun i _ _ h => Γ.post i (horiz (refl μ) h), Γ.type⟩

def snoc (Γ : Ctx n) (μ : Mode) (A : Expr n) : Ctx (n+1) where
  use := Fin.cases (Cell μ) Γ.use
  post i := by
    cases i using Fin.cases
    · exact fun {_ _} h h' => trans h' h
    · exact Γ.post _
  type := Fin.cases (A.ren Fin.succ) fun i => (Γ.type i).ren Fin.succ

@[simp] theorem lock_id (Γ : Ctx n) : Γ.lock plain = Γ := rfl
theorem lock_lock (Γ : Ctx n) (μ ν) : (Γ.lock μ).lock ν = Γ.lock (μ ⋆ ν) := by
  unfold lock; simp only [assoc]

theorem division (Γ : Ctx n) (A : Expr n) (μ ν ρ : Mode) :
    ((Γ.snoc μ A).lock ν).use 0 ρ ↔ Cell μ (ν ⋆ ρ) := Iff.rfl

def second (A x : Expr n) : Expr (n+1) :=
  .path (A.ren Fin.succ) (x.ren Fin.succ) (.var 0)

def paths (Γ : Ctx n) (A x : Expr n) : Ctx (n+2) :=
  (Γ.snoc plain A).snoc plain (second A x)
end Ctx

structure RenOK (Γ : Ctx n) (Δ : Ctx m) (r : Ren m n) : Prop where
  use : ∀ i ρ, Δ.use i ρ → Γ.use (r i) ρ
  type : ∀ i, Γ.type (r i) = (Δ.type i).ren r

variable {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx l}

namespace RenOK
variable {r : Ren m n}
theorem ident (Γ : Ctx n) : RenOK Γ Γ id :=
  ⟨fun _ _ h => h, fun _ => (Expr.ren_id _).symm⟩

theorem key (Γ : Ctx n) {μ ν : Mode} (h : Cell μ ν) :
    RenOK (Γ.lock ν) (Γ.lock μ) id :=
  ⟨fun i ρ => Γ.post i (horiz h (refl ρ)), fun _ => (Expr.ren_id _).symm⟩

theorem lock (e : RenOK Γ Δ r) (μ) : RenOK (Γ.lock μ) (Δ.lock μ) r :=
  ⟨fun i ρ => e.use i (μ ⋆ ρ), e.type⟩

theorem wk (Γ : Ctx n) (μ A) : RenOK (Γ.snoc μ A) Γ Fin.succ :=
  ⟨fun _ _ h => h, fun _ => rfl⟩

theorem comp {s : Ren l m} (e : RenOK Γ Δ r) (d : RenOK Δ Θ s) :
    RenOK Γ Θ (r ∘ s) :=
  ⟨fun i ρ h => e.use _ _ (d.use i ρ h), fun i => by
    rw [Function.comp_apply,e.type,d.type,Expr.ren_ren]⟩

theorem up (e : RenOK Γ Δ r) (μ A) :
    RenOK (Γ.snoc μ (A.ren r)) (Δ.snoc μ A) (LICS.up r) := by
  constructor
  · intro i; cases i using Fin.cases
    · exact fun _ h => h
    · exact e.use _
  · intro i; cases i using Fin.cases with
    | zero =>
      change (A.ren r).ren Fin.succ = (A.ren Fin.succ).ren _
      rw [Expr.ren_ren, Expr.ren_ren]; rfl
    | succ i =>
      change (Γ.type (r i)).ren Fin.succ = ((Δ.type i).ren Fin.succ).ren _
      rw [e.type,Expr.ren_ren,Expr.ren_ren]; rfl
end RenOK

theorem Expr.ren_succ (t : Expr m) (r : Ren m n) :
    (t.ren Fin.succ).ren (up r) = (t.ren r).ren Fin.succ := by
  rw [ren_ren,ren_ren]; rfl

theorem Expr.sub_succ (t : Expr m) (s : Subst m n) :
    (t.ren Fin.succ).sub (lift s) = (t.sub s).ren Fin.succ := by
  rw [ren_sub,sub_ren]; rfl

theorem Expr.drop_single (t : Expr n) (x : Expr n) :
    (t.ren Fin.succ).sub (single x) = t := by
  rw [ren_sub]; exact sub_id _

end RSTT.LICS
