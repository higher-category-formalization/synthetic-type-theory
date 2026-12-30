import Pilot.Prefix

/-!
Ordinary substitution for equality. Recurse on the context supplying
the variables, never on the equality. No term need be lifted back into
the generic premise of (2.2).
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m l : Nat} {B : Base n} {Γ : Ctx n m}

/-- A typed tuple in Θ, with a component for every variable of Γ.
The caller supplies the source derivation separately. -/
structure Fits (B : Base n) (Γ : Ctx n m) (Θ : Ctx n l) (σ : Sub n m l) where
  target : D B Θ .ctx
  vars : ∀ i, D B Θ (.tm (σ i) ((Γ.lookup i).sub σ))

variable {Θ : Ctx n l} {σ : Sub n m l}

def Fits.tail {A : Ty n m} {σ : Sub n (m+1) l} (h : Fits B (Γ.snoc A) Θ σ) :
    Fits B Γ Θ (fun i => σ i.succ) where
  target := h.target
  vars i := by
    have t := h.vars i.succ
    change D B Θ (.tm _ (((Γ.lookup i).sub Sub.shift).sub σ)) at t
    rw [Ty.sub_comp] at t
    exact t

def Fits.head {A : Ty n m} {σ : Sub n (m+1) l} (h : Fits B (Γ.snoc A) Θ σ) :
    D B Θ (.tm (σ 0) (A.sub (fun i : Fin m => σ i.succ))) := by
  have t := h.vars 0
  change D B Θ (.tm _ ((A.sub Sub.shift).sub σ)) at t
  rw [Ty.sub_comp] at t
  exact t

/-- A typed assignment replaces a whole prefix, preserving an arbitrary
dependent suffix. In the snoc step factor the action on the suffix at
the intermediate context Θ, x : A[σ₀]. -/
def Fits.eqOver {m : Nat} {Γ : Ctx n m} {σ : Sub n m l}
    (h : Fits B Γ Θ σ) {k j : Nat} {X : Ctx n k} {Y : Ctx n j} {f : Sub n k j}
    (d : Over Γ Θ σ X Y f) {a b : Tm n k} {C : Ty n k} (e : D B X (.eq a b C)) :
    D B Y (.eq (a.sub f) (b.sub f) (C.sub f)) :=
  match Γ with
  | .nil => by
    let P (z : Σ i, Ctx n i × Sub n k i) :=
      D B z.2.1 (.eq (a.sub z.2.2) (b.sub z.2.2) (C.sub z.2.2))
    change P ⟨_, Y, f⟩
    rw [d.empty]
    exact e.prepend h.target
  | .snoc Γ₀ A => by
    let mid := Θ.snoc (A.sub (fun i => σ i.succ))
    let z := d.factor mid (Sub.lift_one σ)
    have prev := h.tail.eqOver z.first.move e
    have out := D.star h.head z.last prev
    simp only [Tm.sub_comp, Ty.sub_comp, z.comp] at out
    exact out

def D.replaceEq {a b : Tm n m} {A : Ty n m}
    (e : D B Γ (.eq a b A)) (h : Fits B Γ Θ σ) :
    D B Θ (.eq (a.sub σ) (b.sub σ) (A.sub σ)) :=
  h.eqOver .nil e

end Pilot
