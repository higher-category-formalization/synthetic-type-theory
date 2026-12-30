import Foundation.Semantics.Descent.Witness

/-!
# Conversions and equations on computed spines

An interpretation that leaves the underlying element unchanged under
a single conversion admits arbitrary common-target comparisons.
-/
namespace RSTT.Descent.Coordinates
open Ordinary Classifying Semantics
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {a b : Tm S n m} {A C : Ty S n m}
  {D : Coordinates T M}

def CastFree (D : Coordinates T M) :=
  ∀ {n m} {B : Base T n} {Γ : Ctx S n m} {a A C} (w : WFContext B Γ)
    (x : HasType B Γ a A) (e : TyEq B Γ A C),
    D.val (sectionAt w (.conv x e)) = D.val (sectionAt w x)

namespace CastFree
variable (r : D.CastFree)
include r

theorem casts : D.Casts where
  identity x w := r w x _
  compose x p q w := (r w _ q).trans ((r w x p).trans (r w x _).symm)

theorem coherent (L : D.Basic) : D.Coherent where
  toBasic := L
  convert := by
    intro X x y h e _
    have k := r X.wf x.ok e
    exact k.symm.trans (L.tmRaw h rfl)

theorem compare (I : D.TreeIndependent) (x : HasType B Γ a A) (y : HasType B Γ a C)
    (e : TyEq B Γ A C) (w : WFContext B Γ) :
    D.val (sectionAt w x) = D.val (sectionAt w y) :=
  (r w x e).symm.trans (I.tmRaw rfl rfl)

end CastFree

theorem Computes.sound (c : D.Computes) (I : D.TreeIndependent) (s : Step B a b) :
    D.TermEq B Γ a b A := by
  intro w x y
  obtain ⟨z,k⟩ := c s x w
  exact k.trans (I.tmRaw rfl rfl)

theorem Computes.branches (c : D.Computes) (I : D.TreeIndependent)
    {p q} (h : Holds B (.disj p q)) :
    D.TermEq (B.add p) Γ (.glue p q a b) a A ∧
    D.TermEq (B.add q) Γ (.glue p q a b) b A :=
  ⟨Computes.sound c I (.left (bySlot (h.context.cons (leftForm h)) .here)),
   Computes.sound c I (.right (bySlot (h.context.cons (rightForm h)) .here))⟩

end RSTT.Descent.Coordinates
