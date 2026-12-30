import Foundation.Semantics.Descent.Inversion
import Foundation.Semantics.Descent.Cut

/-!
# Semantic equality of open J motives

Track codomains in the induction invariant for type equality. This
remembers equality under both binders without assuming that the
interpretation of dependent product is injective.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

variable {Δ : Ctx S n m} {E : Ty S n m}

def Deep (D : Coordinates T M) {n m : Nat} (B : Base T n) (Γ : Ctx S n m) :
    Ty S n m → Ty S n m → Prop
  | .pi A P, .pi C Q =>
    D.TypeEq B Γ (.pi A P) (.pi C Q) ∧ Deep D B (Γ.snoc A) P Q
  | A, C => D.TypeEq B Γ A C

namespace Deep
theorem top (d : D.Deep B Γ A C) : D.TypeEq B Γ A C := by
  unfold Deep at d
  split at d
  · exact d.1
  · exact d

theorem body {P Q : Ty S n (m+1)} (d : D.Deep B Γ (.pi A P) (.pi C Q)) :
    D.Deep B (Γ.snoc A) P Q := by
  rw [Deep] at d
  exact d.2

theorem motiveEq {P Q : Ty S n (m+2)} (d : D.Deep B Γ (Ty.jType A a P) (Ty.jType C b Q)) :
    D.TypeEq B ((Γ.snoc A).snoc (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))) P Q :=
  top (body (body d))

end Deep

namespace Basic
variable (L : D.Basic)
include L

theorem changeType (h : D.TypeEq B Γ A C) (e : TyEq B Γ A C)
    (r : TypedSubst B Γ Δ Tm.var) : D.TypeEq B Δ A C := by
  intro v x y
  let w := e.regular.ctx
  let f := ordinary w v r
  have aux {Z : Ty S n m} (p : IsType B Γ Z) (q : IsType B Δ Z) :
      M.subTy (D.ty (family w p)) (L.eval f) = D.ty (family v q) :=
    (L.code f _).trans (L.tyRaw ((Ty.sub_id _).trans (Ty.ps_id _)))
  refine (aux e.regular.out.1 x).symm.trans ?_
  rw [h _ _ e.regular.out.2]
  exact aux _ y

theorem deepChange {m : Nat} {Γ Δ : Ctx S n m} {A C : Ty S n m}
    (h : D.Deep B Γ A C) (e : TyEq B Γ A C)
    (r : TypedSubst B Γ Δ Tm.var) : D.Deep B Δ A C := by
  have t := L.changeType h.top e r
  cases A <;> try solve | simpa only [Deep] using t
  cases C <;> try solve | simpa only [Deep] using t
  rw [Deep]
  let d := (piParameters e).1.regular.out.1.changeCtx r
  exact ⟨t, deepChange h.body (piParameters e).2 (r.extendId d (.tyRefl d))⟩
termination_by sizeOf A

theorem deepRefl {m : Nat} {Γ : Ctx S n m} {A : Ty S n m} : D.Deep B Γ A A := by
  have t : D.TypeEq B Γ A A := fun _ _ _ => L.tyRaw rfl
  cases A <;> try solve | simpa only [Deep] using t
  rw [Deep]
  exact ⟨t, deepRefl⟩
termination_by sizeOf A

theorem deepSym {m : Nat} {Γ : Ctx S n m} {A C : Ty S n m}
    (e : TyEq B Γ A C) (h : D.Deep B Γ A C) : D.Deep B Γ C A := by
  have t : D.TypeEq B Γ C A := fun w x y => (h.top w y x).symm
  cases A <;> try solve | simpa only [Deep] using t
  cases C <;> try solve | simpa only [Deep] using t
  rw [Deep]
  let p := piParameters e
  exact ⟨t, L.deepChange (deepSym p.2 h.body) (.tySym p.2) (sameCtx p.1).symm.fit⟩
termination_by sizeOf A

theorem deepTrans {m : Nat} {Γ : Ctx S n m} {A C E : Ty S n m}
    (e : TyEq B Γ A C) (f : TyEq B Γ C E) (h : D.Deep B Γ A C) (i : D.Deep B Γ C E) :
    D.Deep B Γ A E := by
  have t : D.TypeEq B Γ A E :=
    fun w x y => (h.top w x e.regular.out.2).trans (i.top w _ y)
  cases A <;> try solve | simpa only [Deep] using t
  cases E <;> try solve | simpa only [Deep] using t
  cases invert e with
  | pi a b =>
    rw [Deep]
    let q := (piParameters f).2
    exact ⟨t, deepTrans b (q.changeCtx (sameCtx a).fit) h.body
      (L.deepChange i.body q (sameCtx a).fit)⟩
termination_by sizeOf A

end Basic

end Coordinates
end RSTT.Descent
