import LICSModes.Structural

/-!
Availability of variables, branch and double substitution, and the
admissible premises for constructing dependent eliminations.
-/
namespace RSTT.LICS
open Mode
variable {m n : Nat} {Γ : Ctx n} {Δ : Ctx m}

theorem Valid.lookup (hΓ : Valid Γ) (i : Fin n) (ρ) (h : Γ.use i ρ) :
    Derives (Γ.lock ρ) (.ty (Γ.type i)) := by
  induction hΓ generalizing ρ with
  | empty => exact Fin.elim0 i
  | lock _ μ ih => rw [Ctx.lock_lock]; exact ih i _ h
  | @snoc _ μ A Γ _ a ih =>
    cases i using Fin.cases with
    | zero => exact (a.key (ν := ρ) h).ren ((RenOK.wk Γ μ A).lock ρ)
    | succ i => exact (ih i ρ h).ren ((RenOK.wk Γ μ A).lock ρ)

theorem Derives.last {μ ν} (h : Cell μ ν) (Γ : Ctx n) (A : Expr n) :
    Derives ((Γ.snoc μ A).lock ν) (.tm (.var 0) (A.ren Fin.succ)) := by
  apply Derives.var
  change Cell μ (ν ⋆ plain)
  rwa [right]

theorem Derives.second {A x} (a : Derives Γ (.ty A)) (t : Derives Γ (.tm x A)) :
    Derives (Γ.snoc plain A) (.ty (Ctx.second A x)) :=
  .path (a.weaken _ _) (t.weaken _ _) (.last (Mode.refl plain) Γ A)

theorem Valid.paths {A x} (h : Valid Γ) (a : Derives Γ (.ty A)) (t : Derives Γ (.tm x A)) :
    Valid (Γ.paths A x) := (h.snoc (μ := plain) a).snoc (μ := plain) (a.second t)

theorem SubOK.double {A x y p}
    (hy : Derives Γ (.tm y A)) (hp : Derives Γ (.tm p (.path A x y))) :
    SubOK Γ (Γ.paths A x) (LICS.double y p) := by
  apply pair (single (μ := plain) hy)
  simp only [Ctx.second, Expr.sub, Expr.drop_single]; exact hp

theorem SubOK.branch (Γ : Ctx n) (ν μ : Mode) (A : Expr n) :
    SubOK (Γ.snoc (ν ⋆ μ) A) (Γ.snoc ν (.box μ A)) (LICS.branch μ) := by
  apply pair (ofRen (RenOK.wk Γ (ν ⋆ μ) A))
  rw [Expr.var_ren,Expr.ren]
  apply Derives.intro
  rw [Ctx.lock_lock]
  exact .last (Mode.refl _) _ _

theorem Derives.branchTy {A ν μ B}
    (b : Derives (Γ.snoc ν (.box μ A)) (.ty B)) :
    Derives (Γ.snoc (ν ⋆ μ) A) (.ty (B.sub (branch μ))) :=
  b.sub (.branch Γ ν μ A)

theorem Derives.instantiate {A x μ B}
    (d : Derives (Γ.snoc μ A) (.ty B)) (t : Derives (Γ.lock μ) (.tm x A)) :
    Derives Γ (.ty (B.sub (single x))) := d.sub (.single t)

theorem Derives.applyBranch {A x ν μ v} {B : Expr (n+1)}
    (d : Derives (Γ.snoc (ν ⋆ μ) A) (.tm v (B.sub (branch μ))))
    (t : Derives (Γ.lock (ν ⋆ μ)) (.tm x A)) :
    Derives Γ (.tm (v.sub (single x)) (B.sub (single (.intro μ x)))) := by
  simpa only [Judg.sub,motive_beta] using d.sub (.single t)

theorem Expr.eta_domain (B : Expr (n+1)) :
    (B.ren (up Fin.succ)).sub (single (.var 0)) = B := by
  rw [ren_sub]
  have e : (single (.var 0) ∘ up (@Fin.succ n)) = Expr.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [e,sub_id]

theorem Derives.openPi {μ A B f} (h : Derives Γ (.tm f (.pi μ A B))) :
    Derives (Γ.snoc μ A) (.tm (.ap μ (f.ren Fin.succ) (.var 0)) B) := by
  have d : Derives (Γ.snoc μ A)
      (.tm (f.ren Fin.succ) (.pi μ (A.ren Fin.succ) (B.ren (up Fin.succ)))) :=
    h.weaken μ A
  simpa only [Expr.eta_domain] using Derives.ap d (.last (Mode.refl _) _ _)

end RSTT.LICS
