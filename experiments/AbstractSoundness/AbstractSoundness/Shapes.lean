import AbstractSoundness.Soundness
import Foundation.RSTT.Ordinary.Derived.Extension

/-!
# The fresh-shape functor on the classifying category

A fresh shape changes both base and telescope. The point generator of
the congruence crosses that shape by exchange.
-/
namespace RSTT.Classifying
open Ordinary
variable {S : Signature} {T : Theory S} {I : Cube S} {Γ Δ Θ : Context T}
local notation "⟦" t "⟧" => Quotient.mk inferInstance t

def BaseEq.over {n k : Nat} {B : Base T n} {U : Base T k} {ρ η : PSub S n k}
    (r : BaseEq B U ρ η) (ψ : Shape I) :
    BaseEq (B.over ψ) (U.over ψ) (.lift ρ) (.lift η) :=
  match r with
  | .refl h => .refl (h.over ψ)
  | .symm h => .symm (h.over ψ)
  | .trans h k => .trans (h.over ψ) (k.over ψ)
  | .comp h k => by
    have e := (h.over ψ).comp (k.over ψ)
    rw [PSub.lift_comp, PSub.lift_comp] at e
    exact e
  | .point c => by
    have e := (BaseEq.refl (c.under ψ).2.1).comp (.point (c.under ψ).2.2)
    rw [swap_single, swap_single] at e
    exact e

abbrev Context.over (Γ : Context T) (ψ : Shape I) : Context T :=
  ⟨Γ.n + 1, Γ.m, Γ.base.over ψ, Γ.tel.ps .weaken, Γ.wf.rebase (.enter Γ.wf.wf ψ)⟩

def Arrow.over (f : Arrow Δ Γ) (ψ : Shape I) : Arrow (Δ.over ψ) (Γ.over ψ) where
  map := ⟨.lift f.map.points, TSub.ps .weaken f.map.terms⟩
  ok := ⟨f.ok.base.over ψ, by
    have h := f.ok.terms.over ψ
    rw [← Ctx.weak_lift] at h
    exact h⟩

theorem Arrow.over_ty (f : Arrow Δ Γ) (ψ : Shape I) (A : Ty S Γ.n Γ.m) :
    (f.over ψ).ty (A.ps .weaken) = (f.ty A).ps .weaken := by
  simp only [ty, over, Ty.mixed, Ty.ps_comp, PSub.weaken_lift]

theorem Arrow.over_tm (f : Arrow Δ Γ) (ψ : Shape I) (a : Tm S Γ.n Γ.m) :
    (f.over ψ).tm (a.ps .weaken) = (f.tm a).ps .weaken := by
  simp only [tm, over, Tm.mixed, Tm.ps_comp, PSub.weaken_lift]

def Arrow.Agree.over {f g : Arrow Δ Γ} (e : Agree f g) (ψ : Shape I) :
    Agree (f.over ψ) (g.over ψ) where
  points := e.points.over ψ
  vars i := by
    change TmEq _ _ _ _ ((f.over ψ).ty ((Γ.tel.ps .weaken).lookup i))
    rw [Ctx.lookup_ps, Arrow.over_ty]
    exact (e.vars i).rebase (.enter Δ.wf.wf ψ)

def over (ψ : Shape I) (f : Hom Δ Γ) : Hom (Δ.over ψ) (Γ.over ψ) :=
  Quotient.liftOn f (fun x => ⟦x.over ψ⟧) fun _ _ e =>
    Quotient.sound (e.elim fun h => ⟨h.over ψ⟩)

theorem over_id (ψ : Shape I) (Γ : Context T) :
    over ψ (identity Γ) = identity (Γ.over ψ) := by
  refine Quotient.sound ⟨Arrow.Agree.of_map ?_⟩
  simp only [Arrow.over, Arrow.identity, Subst.id, PSub.lift_id]
  rfl

theorem over_comp (ψ : Shape I) (f : Hom Δ Γ) (g : Hom Θ Δ) :
    over ψ (comp f g) = comp (over ψ f) (over ψ g) := by
  induction f using Quotient.inductionOn with
  | _ f =>
  induction g using Quotient.inductionOn with
  | _ g =>
    refine Quotient.sound ⟨Arrow.Agree.of_map ?_⟩
    simp only [Arrow.over, Arrow.comp, Subst.comp, PSub.lift_comp]
    congr 1
    funext i
    simp only [TSub.comp, TSub.ps, Tm.mixed, Tm.ps_comp, PSub.weaken_lift]

def restriction (Γ : Context T) {φ ψ : Shape I} (i : Shape.Inclusion T φ ψ) :
    Arrow (Γ.over φ) (Γ.over ψ) where
  map := .id
  ok := ⟨.restrict Γ.wf.wf i, by
    change TypedSubst _ ((Γ.tel.ps .weaken).ps Point.var) _ _
    rw [Ctx.ps_id]
    exact .id (Γ.over φ).wf⟩

theorem restriction_natural {φ ψ : Shape I} (i : Shape.Inclusion T φ ψ) (f : Hom Δ Γ) :
    comp ⟦restriction Γ i⟧ (over φ f) = comp (over ψ f) ⟦restriction Δ i⟧ := by
  induction f using Quotient.inductionOn with
  | _ f =>
    refine Quotient.sound ⟨Arrow.Agree.of_map ?_⟩
    simp only [Arrow.over, Arrow.comp, restriction, Subst.id_comp, Subst.comp_id]

end RSTT.Classifying
