import Foundation.Semantics.Descent.Structural

/-!
# Semantic cut

Use the one-step representation and reindexing laws to derive congruence
under a typed open expression. The variables in the input telescope can
depend on previous variables. Their equality is tested in the left fibers.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

variable {k : Nat} {Δ : Ctx S n k} {σ τ : TSub S n m k} {x y : Tm S n k}

def ordinary (w : WFContext B Γ) (v : WFContext B Δ) (u : TypedSubst B Γ Δ σ) :
    Arrow (fiber v) (fiber w) := ⟨⟨Point.var,σ⟩, ⟨.id v.wf, by
  change TypedSubst B (Γ.ps Point.var) Δ σ
  rw [Ctx.ps_id]
  exact u⟩⟩

def Tests (D : Coordinates T M) (B : Base T n) (Γ : Ctx S n m) (Δ : Ctx S n k)
    (σ τ : TSub S n m k) : Prop :=
  ∀ i, D.TermEq B Δ (σ i) (τ i) ((Γ.lookup i).sub σ)

theorem Tests.snoc (h : D.Tests B Γ Δ σ τ) (e : D.TermEq B Δ x y (A.sub σ)) :
    D.Tests B (Γ.snoc A) Δ (σ.snoc x) (τ.snoc y) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change D.TermEq _ _ x y ((A.sub TSub.shift).sub _)
    rw [Ty.sub_comp, TSub.shift_snoc]
    exact e
  | succ i =>
    change D.TermEq _ _ (σ i) (τ i) (((Γ.lookup i).sub TSub.shift).sub _)
    rw [Ty.sub_comp, TSub.shift_snoc]
    exact h i

namespace Coherent
variable (L : D.Coherent)
include L

theorem single (e : D.TermEq B Γ a b A) :
    D.Tests B (Γ.snoc A) Γ (TSub.one a) (TSub.one b) := by
  apply Tests.snoc (σ := Tm.var) (τ := Tm.var)
  · exact fun _ _ _ _ => L.tmRaw rfl rfl
  · rw [Ty.sub_id]
    exact e

theorem substitute (w : WFContext B Γ) (v : WFContext B Δ)
    (r : Related B Γ B Δ σ τ) (h : D.Tests B Γ Δ σ τ) :
    L.toBasic.eval (ordinary w v r.left) = L.toBasic.eval (ordinary w v r.right) := by
  apply L.congr
  · refine ⟨.refl (.id v.wf), ?_⟩
    intro i
    change TmEq B Δ (σ i) (τ i) (((Γ.lookup i).ps Point.var).sub σ)
    rw [Ty.ps_id]
    exact r.vars i
  · intro i
    change D.TermEq B Δ (σ i) (τ i) (((Γ.lookup i).ps Point.var).sub σ)
    rw [Ty.ps_id]
    exact h i

theorem typeCut (r : Related B Γ B Δ σ τ) (h : D.Tests B Γ Δ σ τ) (d : IsType B Γ A) :
    D.TypeEq B Δ (A.sub σ) (A.sub τ) := by
  intro v x y
  let w := d.regular.ctx
  have e {μ : TSub S n m k} (u : TypedSubst B Γ Δ μ) (a : IsType B Δ (A.sub μ)) :
      D.ty (family v a) = M.subTy (D.ty (family w d)) (L.toBasic.eval (ordinary w v u)) :=
    (L.tyRaw (B := (family w d).pull (ordinary w v u))
      (congrArg (·.sub μ) (Ty.ps_id A)).symm).trans (L.toBasic.code _ _).symm
  exact (e r.left x).trans ((congrArg _ (L.substitute w v r h)).trans (e r.right y).symm)

theorem cut (r : Related B Γ B Δ σ τ) (h : D.Tests B Γ Δ σ τ) (d : HasType B Γ a A) :
    D.TermEq B Δ (a.sub σ) (a.sub τ) (A.sub σ) := by
  intro v x y
  let w := d.regular.ctx
  have e {μ : TSub S n m k} (u : TypedSubst B Γ Δ μ) (z : HasType B Δ (a.sub μ) (A.sub μ)) :
      D.val (sectionAt v z) = M.subTm (D.val (sectionAt w d)) (L.toBasic.eval (ordinary w v u)) :=
    (L.tmRaw (b := (sectionAt w d).pull (ordinary w v u)) (congrArg (·.sub μ) (Tm.ps_id a)).symm
      (congrArg (·.sub μ) (Ty.ps_id A)).symm).trans (L.toBasic.value _ _).symm
  have f := d.regular.out.typeCongr r
  have g := L.typeCut r h d.regular.out
  let z : HasType B Δ (a.sub τ) (A.sub τ) := .conv y f
  refine (e r.left x).trans ?_
  rw [L.substitute w v r h, ← e r.right z]
  exact L.convert rfl (.tySym f) (g _ _ _).symm

theorem one {P : Ty S n (m+1)} {z : Tm S n (m+1)}
    (t : TmEq B Γ a b A) (e : D.TermEq B Γ a b A) (d : HasType B (Γ.snoc A) z P) :
    D.TermEq B Γ (z.sub (TSub.one a)) (z.sub (TSub.one b)) (P.sub (TSub.one a)) :=
  L.cut (.single t.regular.ctx t) (L.single e) d

end Coherent

end Coordinates
end RSTT.Descent
