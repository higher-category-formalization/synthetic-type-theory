import Foundation.Semantics.Classifying.Presheaves
import Foundation.Semantics.Comprehension

/-!
# Comprehension for the total context category

Any representative of a type class gives a representing object.
Choice enters only when assembling a fixed split structure out of
these witnesses of representability.
-/
namespace RSTT.Classifying
open Ordinary
variable {S : Signature} {T : Language S} {Γ Δ : Context T}
local notation "⟦" t "⟧" => Quotient.mk _ t

namespace Code

def snoc (A : Code Γ) : Context T :=
  ⟨Γ.n, Γ.m + 1, Γ.base, Γ.tel.snoc A.expr, .snoc Γ.wf A.ok⟩

def projection (A : Code Γ) : Arrow A.snoc Γ where
  map := ⟨Point.var, TSub.shift⟩
  ok := ⟨.id Γ.wf.wf, by
    change TypedSubst Γ.base (Γ.tel.ps Point.var) _ _
    rw [Ctx.ps_id]
    exact .shift A.snoc.wf⟩

def last (A : Code Γ) : Value A.snoc :=
  ⟨.var (0 : Fin (Γ.m + 1)), A.expr.sub TSub.shift, .var A.snoc.wf (0 : Fin (Γ.m + 1))⟩

theorem tp_last (A : Code Γ) : tp ⟦A.last⟧ = subTy ⟦A⟧ ⟦A.projection⟧ := by
  refine Quotient.sound ⟨Code.same ?_⟩
  change A.expr.sub TSub.shift = (A.expr.ps Point.var).sub TSub.shift
  rw [Ty.ps_id]

def pair (A : Code Γ) (f : Arrow Δ Γ) (a : Value Δ) (e : Agree a.code (A.pull f)) :
    Arrow Δ A.snoc where
  map := ⟨f.map.points, TSub.snoc f.map.terms a.expr⟩
  ok := ⟨f.ok.base, f.ok.terms.snoc (.conv a.ok e)⟩

theorem p_pair (A : Code Γ) (f : Arrow Δ Γ) (a : Value Δ) (e : Agree a.code (A.pull f)) :
    comp ⟦A.projection⟧ ⟦A.pair f a e⟧ = ⟦f⟧ := Quotient.sound ⟨Arrow.Agree.of_map rfl⟩

theorem q_pair (A : Code Γ) (f : Arrow Δ Γ) (a : Value Δ) (e : Agree a.code (A.pull f)) :
    subTm ⟦A.last⟧ ⟦A.pair f a e⟧ = ⟦a⟧ := by
  have w : (A.last.pull (A.pair f a e)).tp = (A.pull f).expr := by
    change ((A.expr.sub TSub.shift).ps f.map.points).sub (TSub.snoc f.map.terms a.expr) =
      (A.expr.ps f.map.points).sub f.map.terms
    rw [Ty.mixed, Ty.sub_comp]
    rfl
  refine Quotient.sound ⟨⟨?_, .refl (A.last.pull (A.pair f a e)).ok⟩⟩
  rw [w]
  exact .tySym e

theorem represent (A : Code Γ) (f : Hom Δ Γ) (a : Terms Δ) (e : tp a = subTy ⟦A⟧ f) :
    ∃ h : Hom Δ A.snoc, comp ⟦A.projection⟧ h = f ∧ subTm ⟦A.last⟧ h = a := by
  induction f using Quotient.inductionOn with
  | _ f =>
  induction a using Quotient.inductionOn with
  | _ a =>
    obtain ⟨r⟩ := Quotient.exact e
    exact ⟨⟦A.pair f a r⟧, A.p_pair f a r, A.q_pair f a r⟩

theorem unique (A : Code Γ) (f g : Hom Δ A.snoc)
    (p : comp ⟦A.projection⟧ f = comp ⟦A.projection⟧ g)
    (q : subTm ⟦A.last⟧ f = subTm ⟦A.last⟧ g) : f = g := by
  induction f using Quotient.inductionOn with
  | _ f =>
  induction g using Quotient.inductionOn with
  | _ g =>
    obtain ⟨h⟩ := Quotient.exact p
    obtain ⟨k⟩ := Quotient.exact q
    refine Quotient.sound ⟨⟨h.points, ?_⟩⟩
    intro i
    cases i using Fin.cases with
    | zero => exact k.eq
    | succ i =>
      have v := h.vars i
      rw [Arrow.ty_comp] at v
      have t : A.projection.ty (Γ.tel.lookup i) = (Γ.tel.lookup i).sub TSub.shift := by
        change ((Γ.tel.lookup i).ps Point.var).sub TSub.shift = _
        rw [Ty.ps_id]
      rw [t] at v
      exact v

end Code

noncomputable section

def out (A : Types Γ) := (Quotient.exists_rep A).choose

theorem out_eq (A : Types Γ) : ⟦out A⟧ = A := (Quotient.exists_rep A).choose_spec

def extend (A : Types Γ) := (out A).snoc

def p (A : Types Γ) : Hom (extend A) Γ := ⟦(out A).projection⟧
def q (A : Types Γ) : Terms (extend A) := ⟦(out A).last⟧

theorem tp_q (A : Types Γ) : tp (q A) = subTy A (p A) :=
  (out A).tp_last.trans (congrArg (fun B => subTy B (p A)) (out_eq A))

theorem represent (A : Types Γ) (f : Hom Δ Γ) (a : Terms Δ) (e : tp a = subTy A f) :
    ∃ h : Hom Δ (extend A), comp (p A) h = f ∧ subTm (q A) h = a :=
  (out A).represent f a (e.trans (congrArg (fun B => subTy B f) (out_eq A).symm))

/-- A split category with families for the structural reduct of system C. -/
def model (T : Language S) : Semantics.CwF where
  Con := Context T
  Hom := Hom
  id := identity
  comp := comp
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc
  empty := empty T
  drop := drop
  drop_unique := drop_unique
  Ty := Types
  Tm := Terms
  tp := tp
  subTy := subTy
  subTm := subTm
  subTy_id := subTy_id
  subTm_id := subTm_id
  subTy_comp := subTy_comp
  subTm_comp := subTm_comp
  tp_subTm := tp_subTm
  extend := extend
  p := p
  q := q
  tp_q := tp_q
  pair A f a e := (represent A f a e).choose
  p_pair A f a e := (represent A f a e).choose_spec.1
  q_pair A f a e := (represent A f a e).choose_spec.2
  hom_ext A := (out A).unique _ _

end
end RSTT.Classifying
