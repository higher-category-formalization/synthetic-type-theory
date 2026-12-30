import Foundation.RSTT.Ordinary.Weakening

/-!
Ordinary substitution for equality. Recurse on the context supplying
the variables, never on the equality. No term need be lifted back into
the generic premise of (2.2).
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m l : Nat} {B : Base T n} {Γ : Ctx S n m}

/-- A typed tuple in Θ, with a component for every variable of Γ.
The caller supplies the source derivation separately. -/
structure TypedSubst (B : Base T n) (Γ : Ctx S n m) (Θ : Ctx S n l) (σ : TSub S n m l) where
  target : Derivation B Θ .ctx
  vars : ∀ i, Derivation B Θ (.tm (σ i) ((Γ.lookup i).sub σ))

variable {Θ : Ctx S n l} {σ : TSub S n m l}

def TypedSubst.tail {A : Ty S n m} {σ : TSub S n (m+1) l} (h : TypedSubst B (Γ.snoc A) Θ σ) :
    TypedSubst B Γ Θ (fun i => σ i.succ) where
  target := h.target
  vars i := by
    have t := h.vars i.succ
    change Derivation B Θ (.tm _ (((Γ.lookup i).sub TSub.shift).sub σ)) at t
    rw [Ty.sub_comp] at t
    exact t

def TypedSubst.head {A : Ty S n m} {σ : TSub S n (m+1) l} (h : TypedSubst B (Γ.snoc A) Θ σ) :
    Derivation B Θ (.tm (σ 0) (A.sub (fun i : Fin m => σ i.succ))) := by
  have t := h.vars 0
  change Derivation B Θ (.tm _ ((A.sub TSub.shift).sub σ)) at t
  rw [Ty.sub_comp] at t
  exact t

/-- A typed assignment replaces a whole prefix, preserving an arbitrary
dependent suffix. In the snoc step factor the action on the suffix at
the intermediate context Θ, x : A[σ₀]. -/
def TypedSubst.eqOver {m : Nat} {Γ : Ctx S n m} {σ : TSub S n m l}
    (h : TypedSubst B Γ Θ σ) {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    (d : Over Γ Θ σ X Y f) {a b : Tm S n k} {C : Ty S n k} (e : Derivation B X (.eq a b C)) :
    Derivation B Y (.eq (a.sub f) (b.sub f) (C.sub f)) :=
  match Γ with
  | .nil => by
    let P (z : Σ i, Ctx S n i × TSub S n k i) :=
      Derivation B z.2.1 (.eq (a.sub z.2.2) (b.sub z.2.2) (C.sub z.2.2))
    change P ⟨_, Y, f⟩
    rw [d.empty]
    exact e.prepend h.target
  | .snoc Γ₀ A => by
    let mid := Θ.snoc (A.sub (fun i => σ i.succ))
    let z := d.factor mid (TSub.lift_one σ)
    have prev := h.tail.eqOver z.first.move e
    have out := Derivation.star h.head z.last prev
    simp only [Tm.sub_comp, Ty.sub_comp, z.comp] at out
    exact out

def Derivation.replaceEq {a b : Tm S n m} {A : Ty S n m}
    (e : Derivation B Γ (.eq a b A)) (h : TypedSubst B Γ Θ σ) :
    Derivation B Θ (.eq (a.sub σ) (b.sub σ) (A.sub σ)) :=
  h.eqOver .nil e

end RSTT.Ordinary
