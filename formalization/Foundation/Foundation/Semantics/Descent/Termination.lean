import Foundation.Semantics.Descent.Access

/-!
# Accessibility from any one typing

All point assignments are accepted, independently of the ambient face.
This matters for a step obtained only after restricting to a subface.
-/
namespace RSTT.Descent.Access
open Ordinary
variable {S : Signature} {T : Language S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m} {A C : Ty S n m} {a b : Tm S n m}

@[simp] theorem erase_ps {n m k} (A : Ty S n m) (ρ : PSub S n k) :
    erase (A.ps ρ) = erase A :=
  match A with
  | .unit | .symbol .. | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, erase, erase_ps]

@[simp] theorem erase_sub {n m k} (A : Ty S n m) (σ : TSub S n m k) :
    erase (A.sub σ) = erase A :=
  match A with
  | .unit | .symbol .. | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, erase, erase_sub]

theorem erase_eq {n m} {B : Base T n} {Γ : Ctx S n m} {A C : Ty S n m}
    (e : TyEq B Γ A C) : erase A = erase C :=
  match e with
  | .tyRefl _ | .symbolEq .. | .pathEq .. => rfl
  | .tySym e => (erase_eq e).symm
  | .tyTrans e f => (erase_eq e).trans (erase_eq f)
  | .piEq _ e f => by simp only [erase, erase_eq e, erase_eq f]
  | .sigmaEq _ e f => by simp only [erase, erase_eq e, erase_eq f]
  | .extEq _ _ e _ => congrArg Simple.shape (erase_eq e)

def Env (Γ : Ctx S n m) (σ : TSub S 0 m 0) :=
  ∀ i, Red (erase (Γ.lookup i)) (σ i)

theorem Env.snoc {σ : TSub S 0 m 0} (h : Env Γ σ) {x : Closed S}
    (r : Red (erase A) x) : Env (Γ.snoc A) (.comp (.lift σ) (.one x)) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Red (erase (A.sub .shift)) x
    rw [erase_sub]; exact r
  | succ i =>
    change Red (erase ((Γ.lookup i).sub .shift)) (((σ i).ren Fin.succ).sub (.one x))
    rw [erase_sub,Tm.ren_sub]
    exact (σ i).sub_id.symm ▸ h i

theorem Env.over {σ : TSub S 0 m 0} (h : Env Γ σ) : Env (Γ.ps .weaken) σ := by
  intro i
  rw [Ctx.lookup_ps, erase_ps]
  exact h i

def Test (ρ : PSub S n 0) (σ : TSub S 0 m 0) : Judgment S n m → Prop
  | .tm a A => Red (erase A) ((a.ps ρ).sub σ)
  | .ty A => ∀ {x}, Inside ((A.ps ρ).sub σ) x → Safe x
  | _ => True

theorem accessible {n m} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    (d : Derivation B Γ z) (ρ : PSub S n 0) {σ : TSub S 0 m 0} (h : Env Γ σ) :
    Test ρ σ z := by
  induction d with
  | var _ i _ => exact h i
  | unit => exact dummy _
  | conv _ e x _ => simp only [Test, ← erase_eq e]; exact x ρ h
  | lam _ _ _ b =>
    simp only [Test, erase, Tm.ps, Tm.sub]
    apply lambda
    intro x r
    rw [Tm.sub_comp]
    exact b ρ (h.snoc r)
  | app _ _ f x =>
    simp only [Test, erase_sub]
    exact (f ρ h).2 _ (x ρ h)
  | pair _ _ _ _ _ _ x y =>
    have v := y ρ h
    simp only [Test, erase_sub] at v
    exact pair (x ρ h) v
  | fst _ x => exact (x ρ h).2.1
  | snd _ x => simp only [Test, erase_sub]; exact (x ρ h).2.2
  | introId _ x =>
    simp only [Test, Tm.ps,Tm.sub]
    refine expand _ trivial ?_ ?_
    · intro _ i; cases i; exact safe (x ρ h)
    · intro _ i; cases i
  | idElim _ _ _ t x v =>
    simp only [Test, Tm.ps,Tm.sub,Ty.jType_ps,Ty.jType_sub]
    refine expand _ trivial ?_ ?_
    · intro _ i
      cases i with
      | centerJ => rw [center_j]; exact safe (x ρ h)
      | annotation p =>
        apply t ρ h
        simpa only [Ty.jType_ps, Ty.jType_sub] using p
      | baseJ => exact safe (v ρ h)
    · intro _ i; cases i
  | abort =>
    simp only [Test, Tm.ps,Tm.sub]
    exact expand _ trivial (by intro _ i; cases i) (by intro _ i; cases i)
  | glue _ _ _ _ _ _ x y _ =>
    simp only [Test, Tm.ps,Tm.sub]
    refine expand _ trivial ?_ ?_
    · intro _ i; cases i
    · intro _ i; cases i; exact x ρ h; exact y ρ h
  | extIntro _ _ _ _ _ _ _ _ _ y _ =>
    simp only [Test, Tm.ps,Tm.sub,erase]
    apply extend
    intro s
    rw [← Tm.point_sub,Tm.ps_comp]
    exact y _ h.over
  | evalAt _ _ _ _ f _ =>
    simp only [Test, erase_ps]
    exact (f ρ h).2 _

  | unitF => simp only [Test, Ty.ps, Ty.sub]; intro _ p; cases p
  | symbolF _ _ _ _ _ t =>
    simp only [Test, Ty.ps, Ty.sub]
    intro _ p
    cases p with
    | arg j => exact safe ((t j) ρ h)
  | pathF _ _ _ t u v =>
    simp only [Test, Ty.ps, Ty.sub]
    intro _ p
    cases p with
    | carrier r => exact t ρ h r
    | lhs => exact safe (u ρ h)
    | rhs => exact safe (v ρ h)
  | piF _ _ t u =>
    simp only [Test, Ty.ps, Ty.sub]
    intro _ p
    cases p with
    | dom r => exact t ρ h r
    | cod r =>
      rw [Ty.sub_comp] at r
      exact u ρ (h.snoc (dummy _)) r
  | sigmaF _ _ t u =>
    simp only [Test, Ty.ps, Ty.sub]
    intro _ p
    cases p with
    | fst r => exact t ρ h r
    | snd r =>
      rw [Ty.sub_comp] at r
      exact u ρ (h.snoc (dummy _)) r
  | extF _ _ _ _ _ t u =>
    simp only [Test, Ty.ps, Ty.sub]
    intro _ p
    cases p with
    | ext r =>
      rw [← Ty.point_sub, Ty.ps_comp] at r
      exact t _ h.over r
    | boundary =>
      rw [← Tm.point_sub, Tm.ps_comp]
      exact safe (u _ h.over)
  | _ => trivial

theorem fundamental (d : HasType B Γ a A) (ρ : PSub S n 0) {σ : TSub S 0 m 0} (h : Env Γ σ) :
    Red (erase A) ((a.ps ρ).sub σ) := accessible d ρ h

theorem typeSafe (d : IsType B Γ A) (ρ : PSub S n 0) {σ : TSub S 0 m 0} (h : Env Γ σ) :
    ∀ {x}, Inside ((A.ps ρ).sub σ) x → Safe x := accessible d ρ h

def close (a : Tm S n m) : Closed S := (a.ps (fun _ => .unit)).sub (fun _ => .unit)

theorem termination (d : HasType B Γ a A) : Safe (close a) :=
  safe (fundamental d _ (fun _ => dummy _))

theorem jump (r : Step B a b) : Jump (close a) (close b) := by
  induction r with
  | pi =>
    unfold close
    rw [Tm.mixed, TSub.ps_one, Tm.inst_sub]
    exact .pi
  | ext =>
    unfold close
    rw [Tm.point_ps,Tm.point_sub]
    exact .shape
  | fstPair => exact .first
  | sndPair => exact .second
  | left => exact .left
  | right => exact .right
  | app _ ih => exact .app ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | eval _ ih => exact .eval ih

theorem lamChild (b : Tm S n (m+1)) : Child (close (.lam b)) (close b) := by
  unfold close
  conv => rhs; rw [← TSub.lift_one (fun _ : Fin (m+1) => (.unit : Closed S)), ← Tm.sub_comp]
  exact .lam

theorem pointChild {I : Cube S} (ψ : Shape I) (b : Tm S (n+1) m) :
    Child (close (.extLam ψ b)) (close b) := by
  let ρ : PSub S n 0 := fun _ => .unit
  have h : PSub.comp (PSub.lift ρ) (.single .unit) = (fun _ => .unit) := by
    funext i
    cases i using Fin.cases <;> rfl
  have d : Child (close (.extLam ψ b))
      (((b.ps (.lift ρ)).sub (.ps .weaken (fun _ => .unit))).ps (.single .unit)) := .ext
  rw [← Tm.point_sub,Tm.ps_comp,h] at d
  exact d

theorem centerChild (P : Ty S n (m+2)) :
    Child (close (.j (Ty.jType A a P) b)) (close a) := by
  have h : Child (close (.j (Ty.jType A a P) b))
      (center (((Ty.jType A a P).ps (fun _ => .unit)).sub (fun _ => .unit))) := .centerJ
  rw [Ty.jType_ps, Ty.jType_sub, center_j] at h
  exact h

end RSTT.Descent.Access
