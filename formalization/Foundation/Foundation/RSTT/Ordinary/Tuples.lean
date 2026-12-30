import Foundation.RSTT.Ordinary.Dependent

/-!
# Extending tuples by a dependent component

Related tuples compare the new components in the *left* fiber.
The right typing follows by type congruence. No equality of raw
types or of derivation trees is required.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l k : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {A : Ty S n m} {P : Ty S n (m+1)}
  {a b : Tm S n m}

namespace TSub

def snoc (σ : TSub S n m l) (x : Tm S n l) : TSub S n (m+1) l :=
  Fin.cases x σ

/-- Forget the two newest variables. -/
def dropTwo : TSub S n m (m+2) := comp shift shift

def two (a b : Tm S n m) : TSub S n (m+2) m := snoc (one a) b

@[simp] theorem shift_snoc (σ : TSub S n m l) (x : Tm S n l) :
    comp shift (snoc σ x) = σ := rfl

theorem lift_one_arg (σ : TSub S n m l) (x : Tm S n l) :
    comp (lift σ) (one x) = snoc σ x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((σ i).ren Fin.succ).sub (one x) = σ i
    rw [Tm.ren_sub]
    exact (σ i).sub_id

theorem comp_id (σ : TSub S n m l) : comp σ Tm.var = σ :=
  funext fun i => (σ i).sub_id

theorem id_comp (σ : TSub S n m l) : comp Tm.var σ = σ := rfl

theorem assoc (σ : TSub S n m l) (τ : TSub S n l k) {j} (υ : TSub S n k j) :
    comp (comp σ τ) υ = comp σ (comp τ υ) :=
  funext fun i => (σ i).sub_comp τ υ

end TSub

def TypedSubst.id (w : WFContext B Γ) : TypedSubst B Γ Γ Tm.var :=
  (CtxEq.refl w).fit

def TypedSubst.comp {μ : TSub S n l k} (f : TypedSubst B Γ Θ σ)
    (g : TypedSubst B Θ Ω μ) : TypedSubst B Γ Ω (TSub.comp σ μ) :=
  f.compose (.id g.target) g

def TypedSubst.snoc {x : Tm S n l} (h : TypedSubst B Γ Θ σ)
    (v : HasType B Θ x (A.sub σ)) : TypedSubst B (Γ.snoc A) Θ (TSub.snoc σ x) where
  target := h.target
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change HasType B Θ x ((A.sub TSub.shift).sub _)
      rw [Ty.sub_comp, TSub.shift_snoc]
      exact v
    | succ i =>
      change HasType B Θ (σ i) (((Γ.lookup i).sub TSub.shift).sub _)
      rw [Ty.sub_comp, TSub.shift_snoc]
      exact h.vars i

def TypedSubst.two (x : HasType B Γ a A) (y : HasType B Γ b (P.sub (TSub.one a))) :
    TypedSubst B ((Γ.snoc A).snoc P) Γ (TSub.two a b) :=
  (TypedSubst.one x.regular.ctx x).snoc y

def Related.refl (h : TypedSubst B Γ Θ σ) : Related B Γ B Θ σ σ :=
  ⟨.id h.target, h, h, fun i => .refl (h.vars i)⟩

def Related.snoc {x y : Tm S n l} (h : Related B Γ B Θ σ τ) (d : IsType B Γ A)
    (e : TmEq B Θ x y (A.sub σ)) :
    Related B (Γ.snoc A) B Θ (TSub.snoc σ x) (TSub.snoc τ y) where
  faces := h.faces
  left := h.left.snoc e.regular.out.2.1
  right := h.right.snoc (.conv e.regular.out.2.2 (d.typeCongr h))
  vars i := by
    cases i using Fin.cases with
    | zero =>
      change TmEq B Θ x y ((A.sub TSub.shift).sub _)
      rw [Ty.sub_comp, TSub.shift_snoc]
      exact e
    | succ i =>
      change TmEq B Θ (σ i) (τ i) (((Γ.lookup i).sub TSub.shift).sub _)
      rw [Ty.sub_comp, TSub.shift_snoc]
      exact h.vars i

end RSTT.Ordinary
