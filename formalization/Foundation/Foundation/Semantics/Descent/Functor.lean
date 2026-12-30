import Foundation.Semantics.Descent.Coordinates

/-!
# From coordinate maps to a realization

Descent to the quotient takes place only after evaluation. Preservation
of all display pullback squares is a consequence of the one-step
representation property, including at test contexts outside the image.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying

universe o h t s o' h' t' s'
variable {N : CwF.{o,h,t,s}} {M : CwF.{o',h',t',s'}}

/-- A functor preserving types, terms and representation of comprehension.
There is no chosen comparison of context extensions. -/
structure DisplayFunctor (N : CwF.{o,h,t,s}) (M : CwF.{o',h',t',s'}) where
  obj : N.Con → M.Con
  act : ∀ {X Y}, N.Hom Y X → M.Hom (obj Y) (obj X)
  id : ∀ X, act (N.id X) = M.id _
  comp : ∀ {X Y Z} (f : N.Hom Y X) (g : N.Hom Z Y),
    act (N.comp f g) = M.comp (act f) (act g)
  ty : ∀ {X}, N.Ty X → M.Ty (obj X)
  val : ∀ {X}, N.Tm X → M.Tm (obj X)
  tp : ∀ {X} (a : N.Tm X), M.tp (val a) = ty (N.tp a)
  subTy : ∀ {X Y} (f : N.Hom Y X) (A : N.Ty X),
    M.subTy (ty A) (act f) = ty (N.subTy A f)
  subTm : ∀ {X Y} (f : N.Hom Y X) (a : N.Tm X),
    M.subTm (val a) (act f) = val (N.subTm a f)
  represent : ∀ {X} (A : N.Ty X) {W : M.Con} (u : M.Hom W (obj X)) (a : M.Tm W),
    M.tp a = M.subTy (ty A) u →
    ∃ v : M.Hom W (obj (N.extend A)), M.comp (act (N.p A)) v = u ∧
      M.subTm (val (N.q A)) v = a ∧
      ∀ z, M.comp (act (N.p A)) z = u → M.subTm (val (N.q A)) z = a → z = v

namespace DisplayFunctor
variable (F : DisplayFunctor N M) {X Y : N.Con} {W : M.Con}

theorem tp_q (A : N.Ty X) :
    M.tp (F.val (N.q A)) = M.subTy (F.ty A) (F.act (N.p A)) := by
  rw [F.tp, N.tp_q, F.subTy]

theorem ext (A : N.Ty X) {u v : M.Hom W (F.obj (N.extend A))}
    (p : M.comp (F.act (N.p A)) u = M.comp (F.act (N.p A)) v)
    (q : M.subTm (F.val (N.q A)) u = M.subTm (F.val (N.q A)) v) : u = v := by
  have t := F.represent A (M.comp (F.act (N.p A)) v) (M.subTm (F.val (N.q A)) v)
    (by rw [M.tp_subTm, F.tp_q, M.subTy_comp])
  obtain ⟨_, _, _, k⟩ := t
  exact (k _ p q).trans (k _ rfl rfl).symm

theorem cartesian (A : N.Ty X) (f : N.Hom Y X) (B : N.Ty Y) (e : B = N.subTy A f) :
    M.Cartesian (F.act f) (F.act (N.p A)) (F.act (N.p B)) (F.act (N.lift A f B e)) := by
  have p : M.comp (F.act (N.p A)) (F.act (N.lift A f B e)) =
      M.comp (F.act f) (F.act (N.p B)) := by rw [← F.comp, N.p_lift, F.comp]
  have q : M.subTm (F.val (N.q A)) (F.act (N.lift A f B e)) = F.val (N.q B) := by
    rw [F.subTm, N.q_lift]
  refine ⟨p, ?_⟩
  intro Z u v w
  have r : M.tp (M.subTm (F.val (N.q A)) v) = M.subTy (F.ty B) u := by
    rw [M.tp_subTm, F.tp_q, M.subTy_comp, ← w, ← M.subTy_comp, F.subTy, ← e]
  obtain ⟨z, a, b, k⟩ := F.represent B u _ r
  refine ⟨z, a, F.ext A ?_ ?_, ?_⟩
  · rw [← M.assoc, p, M.assoc, a, w]
  · rw [← M.subTm_comp, q, b]
  · intro y g h
    apply k _ g
    rw [← q, M.subTm_comp, h]

def realization : Realization N M where
  obj := F.obj
  map := F.act
  id := F.id
  comp := F.comp
  pullback := F.cartesian

def classifier (A : N.Ty X) : F.realization.Classifier A where
  code := F.ty A
  generic := F.val (N.q A)
  typed := F.tp_q A
  represent := F.represent A

/-- The old interpretation by pulling back the generic term returns the
original term coordinate exactly. -/
theorem interpret (A : N.Ty X) (x : N.At A) :
    ((F.classifier A).interpret x).val = F.val x.val := by
  change M.subTm (F.val (N.q A)) (F.act (N.graph x).val) = _
  rw [F.subTm]
  exact congrArg F.val (congrArg Subtype.val (N.read_graph x))

end DisplayFunctor

namespace Coordinates.Laws
variable {S : Signature} {T : Language S} {Γ Δ Θ : Context T}
  {D : Coordinates T M} (L : D.Laws)
local notation "⟦" t "⟧" => Quotient.mk inferInstance t

noncomputable section

def act (f : Hom Δ Γ) : M.Hom (D.obj Δ) (D.obj Γ) :=
  Quotient.liftOn f (fun g => L.toBasic.eval g) (by
    intro a b h
    exact h.elim fun e => L.respects e)

def family (A : Types Γ) : M.Ty (D.obj Γ) :=
  Quotient.liftOn A D.ty (by
    intro A B h
    exact h.elim fun e => L.tyEq e)

def element (a : Terms Γ) : M.Tm (D.obj Γ) :=
  Quotient.liftOn a D.val (by
    intro a b h
    exact h.elim fun e => L.tmEq e)

theorem pair_quot (A : Types Γ) {W : M.Con} (u : M.Hom W (D.obj Γ)) (a : M.Tm W)
    (e : M.tp a = M.subTy (L.family A) u) :
    ∃ v : M.Hom W (D.obj (extend A)), M.comp (L.act (p A)) v = u ∧
      M.subTm (L.element (q A)) v = a ∧
      ∀ z, M.comp (L.act (p A)) z = u → M.subTm (L.element (q A)) z = a → z = v := by
  have t : D.ty (out A) = L.family A := congrArg L.family (out_eq A)
  have r : L.act (p A) = D.proj (out A) := L.toBasic.projection _
  rw [r]
  exact L.pair (out A) u a (by rw [t, e])

def functor : DisplayFunctor (model T) M where
  obj := D.obj
  act := fun f => L.act f
  id := L.toBasic.unit
  comp := by
    intro Γ Δ Θ f g
    induction f using Quotient.inductionOn with
    | _ f =>
    induction g using Quotient.inductionOn with
    | _ g => exact L.toBasic.comp f g
  ty := fun A => L.family A
  val := fun a => L.element a
  tp := by
    intro Γ a
    induction a using Quotient.inductionOn with
    | _ a => exact L.typed a
  subTy := by
    intro Γ Δ f A
    induction f using Quotient.inductionOn with
    | _ f =>
    induction A using Quotient.inductionOn with
    | _ A => exact L.toBasic.code f A
  subTm := by
    intro Γ Δ f a
    induction f using Quotient.inductionOn with
    | _ f =>
    induction a using Quotient.inductionOn with
    | _ a => exact L.toBasic.value f a
  represent := L.pair_quot

/-- All classified terms, with no filter on the typing derivation. -/
theorem recover (a : Value Γ) :
    (Classifying.interpret (L.functor.classifier (X := Γ) ⟦a.code⟧) a.ok).val = D.val a :=
  L.functor.interpret _ (term a.code a.ok)

end
end Coordinates.Laws
end RSTT.Descent
