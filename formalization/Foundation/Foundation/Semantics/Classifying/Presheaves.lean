import Foundation.Semantics.Classifying.Arrows

/-!
# Type codes and typed terms

All typing data come from the current ordinary layer. A typed term
records its type. Distinct typable instances of the same unannotated
lambda remain separate unless their types are judgmentally equal.
-/

namespace RSTT.Classifying
open Ordinary
variable {S : Signature} {T : Language S} {Γ Δ Θ : Context T}

structure Code (Γ : Context T) where
  expr : Ty S Γ.n Γ.m
  ok : IsType Γ.base Γ.tel expr

structure Value (Γ : Context T) where
  expr : Tm S Γ.n Γ.m
  tp : Ty S Γ.n Γ.m
  ok : HasType Γ.base Γ.tel expr tp

namespace Code

abbrev Agree (A B : Code Γ) := TyEq Γ.base Γ.tel A.expr B.expr

instance setoid (Γ : Context T) : Setoid (Code Γ) where
  r A B := Nonempty (Agree A B)
  iseqv := ⟨fun A => ⟨.tyRefl A.ok⟩, fun r => r.elim fun h => ⟨.tySym h⟩,
    fun r s => r.elim fun h => s.elim fun k => ⟨.tyTrans h k⟩⟩

def pull (A : Code Γ) (f : Arrow Δ Γ) : Code Δ :=
  ⟨f.ty A.expr, A.ok.reindex f.ok⟩

def pullAgree {A B : Code Γ} {f g : Arrow Δ Γ} (r : Agree A B) (s : f.Agree g) :
    Agree (A.pull f) (B.pull g) := .tyTrans (r.reindex f.ok) (s.types B.ok)

def same {A B : Code Γ} (e : A.expr = B.expr) : Agree A B := by
  unfold Agree
  rw [← e]
  exact .tyRefl A.ok

end Code

namespace Value

def code (a : Value Γ) : Code Γ := ⟨a.tp, a.ok.regular.out⟩

structure Agree (a b : Value Γ) where
  ty : TyEq Γ.base Γ.tel a.tp b.tp
  eq : TmEq Γ.base Γ.tel a.expr b.expr a.tp

def Agree.refl (a : Value Γ) : Agree a a := ⟨.tyRefl a.code.ok, .refl a.ok⟩

def Agree.symm {a b : Value Γ} (r : Agree a b) : Agree b a :=
  ⟨.tySym r.ty, .eqConv (.sym r.eq) r.ty⟩

def Agree.trans {a b c : Value Γ} (r : Agree a b) (s : Agree b c) : Agree a c :=
  ⟨.tyTrans r.ty s.ty, .trans r.eq (.eqConv s.eq (.tySym r.ty))⟩

instance setoid (Γ : Context T) : Setoid (Value Γ) where
  r a b := Nonempty (Agree a b)
  iseqv := ⟨fun a => ⟨.refl a⟩, fun r => r.elim fun h => ⟨h.symm⟩,
    fun r s => r.elim fun h => s.elim fun k => ⟨h.trans k⟩⟩

def pull (a : Value Γ) (f : Arrow Δ Γ) : Value Δ :=
  ⟨f.tm a.expr, f.ty a.tp, a.ok.reindex f.ok⟩

def pullAgree {a b : Value Γ} {f g : Arrow Δ Γ} (r : Agree a b) (s : f.Agree g) :
    Agree (a.pull f) (b.pull g) :=
  ⟨.tyTrans (r.ty.reindex f.ok) (s.types b.code.ok),
    .trans (r.eq.reindex f.ok) (.eqConv (s.terms b.ok) (.tySym (r.ty.reindex f.ok)))⟩

def same {a b : Value Γ} (t : a.tp = b.tp) (e : a.expr = b.expr) : Agree a b := by
  refine ⟨Code.same (A := a.code) (B := b.code) t, ?_⟩
  rw [← e]
  exact .refl a.ok

end Value

local notation "⟦" t "⟧" => Quotient.mk _ t

abbrev Types (Γ : Context T) := Quotient (Code.setoid Γ)
abbrev Terms (Γ : Context T) := Quotient (Value.setoid Γ)

def tp (a : Terms Γ) : Types Γ :=
  Quotient.liftOn a (fun x => ⟦x.code⟧) (by
    intro x y r
    exact Quotient.sound (r.elim fun h => ⟨h.ty⟩))

def subTy (A : Types Γ) (f : Hom Δ Γ) : Types Δ :=
  Quotient.liftOn₂ A f (fun x h => ⟦x.pull h⟧) (by
    intro _ _ _ _ r s
    exact Quotient.sound (r.elim fun u => s.elim fun v => ⟨Code.pullAgree u v⟩))

def subTm (a : Terms Γ) (f : Hom Δ Γ) : Terms Δ :=
  Quotient.liftOn₂ a f (fun x h => ⟦x.pull h⟧) (by
    intro _ _ _ _ r s
    exact Quotient.sound (r.elim fun u => s.elim fun v => ⟨Value.pullAgree u v⟩))

theorem subTy_id (A : Types Γ) : subTy A (identity Γ) = A := by
  induction A using Quotient.inductionOn with
  | _ A => exact Quotient.sound ⟨Code.same (Arrow.ty_id A.expr)⟩

theorem subTm_id (a : Terms Γ) : subTm a (identity Γ) = a := by
  induction a using Quotient.inductionOn with
  | _ a => exact Quotient.sound ⟨Value.same (Arrow.ty_id a.tp) (Arrow.tm_id a.expr)⟩

theorem subTy_comp (A : Types Γ) (f : Hom Δ Γ) (g : Hom Θ Δ) :
    subTy (subTy A f) g = subTy A (comp f g) := by
  induction A using Quotient.inductionOn with
  | _ A =>
  induction f using Quotient.inductionOn with
  | _ f =>
  induction g using Quotient.inductionOn with
  | _ g => exact Quotient.sound ⟨Code.same (f.ty_comp g A.expr).symm⟩

theorem subTm_comp (a : Terms Γ) (f : Hom Δ Γ) (g : Hom Θ Δ) :
    subTm (subTm a f) g = subTm a (comp f g) := by
  induction a using Quotient.inductionOn with
  | _ a =>
  induction f using Quotient.inductionOn with
  | _ f =>
  induction g using Quotient.inductionOn with
  | _ g => exact Quotient.sound ⟨Value.same (f.ty_comp g a.tp).symm (f.tm_comp g a.expr).symm⟩

theorem tp_subTm (a : Terms Γ) (f : Hom Δ Γ) : tp (subTm a f) = subTy (tp a) f := by
  induction a using Quotient.inductionOn with
  | _ a =>
  induction f using Quotient.inductionOn with
  | _ f => exact Quotient.sound ⟨Code.same rfl⟩

end RSTT.Classifying
