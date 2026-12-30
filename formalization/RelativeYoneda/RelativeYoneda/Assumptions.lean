import RelativeYoneda.Uniform

/-! Discharge finite dependent lists of hypotheses in the open model. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {L : Profile} {n m k j : Nat} {B : Base (language L) n} {Γ : Ctx sig n m}
    {Δ : Ctx sig n k} {Θ : Ctx sig n j} {A : Ty sig n m} {P : Ty sig n (m+1)}
    {M : Open.Model.{u} L} {W V : Double.{u}}

/-- Each new hypothesis can refer to every earlier one. -/
inductive Assumptions (M : Open.Model.{u} L) (B : Base (language L) n) (Γ : Ctx sig n m) :
    ∀ {k : Nat}, Ctx sig n k → Type where
| nil : Assumptions M B Γ Γ
| snoc {k : Nat} {Δ : Ctx sig n k} {H : Ty sig n k} (prev : Assumptions M B Γ Δ)
      (form : IsType B Δ H) (proof : Real M B Δ H) : Assumptions M B Γ (Δ.snoc H)

namespace Assumptions
variable {e : Env (stage B) m W} {u' : Env (stage B) k W}

def raise {k : Nat} {Δ : Ctx sig n k} (xs : Assumptions M B Γ Δ) (A : Ty sig n m) : Ty sig n k :=
  match xs with
  | .nil => A
  | .snoc prev _ _ => (prev.raise A).sub .shift

def concat {j : Nat} {Θ : Ctx sig n j} (ys : Assumptions M B Δ Θ) (xs : Assumptions M B Γ Δ) :
    Assumptions M B Γ Θ :=
  match ys with
  | .nil => xs
  | .snoc prev form proof => .snoc (prev.concat xs) form proof

/-- The graph records the chosen sections, so that they can be pulled back together. -/
inductive Supplies (e : Env (stage B) m W) :
    ∀ {k : Nat} {Δ : Ctx sig n k}, Assumptions M B Γ Δ → Env (stage B) k W → Prop where
| nil : Supplies e .nil e
| snoc {k : Nat} {Δ : Ctx sig n k} {H : Ty sig n k} {xs : Assumptions M B Γ Δ}
      {d : IsType B Δ H} {r : Real M B Δ H} {e' : Env (stage B) k W} {T : FamilyAt W}
      (b : Supplies e xs e') (a : Named (@M.table) e' H T) (s : T.Value) :
      Supplies e (.snoc xs d r) (supply (T := T) e' s)

variable {xs : Assumptions M B Γ Δ}

theorem Supplies.legal (a : Legal (@M.table) Γ e) (r : Supplies e xs u') :
    Legal (@M.table) Δ u' := by
  induction r with
  | nil => exact a
  | @snoc _ _ _ _ d _ _ _ _ b s ih => exact extendInput (M := M) d.regular.ctx.wf ih b s

theorem Supplies.pull (r : Supplies e xs u') (g : Hom V W) :
    Supplies (e.pull g) xs (u'.pull g) := by
  induction r with
  | nil => exact .nil
  | @snoc _ _ _ _ d _ _ T _ b s ih =>
    rw [bind_pull]
    exact .snoc ih (name_pull d.regular.ctx.wf b g) (s.pull g)

theorem Supplies.keep (r : Supplies e xs u') {T : FamilyAt W} (a : Named (@M.table) e A T) :
    Named (@M.table) u' (xs.raise A) T := by
  induction r with
  | nil => exact a
  | @snoc _ _ _ _ d _ _ Z _ b s ih =>
    exact name_pull d.regular.ctx.wf (ih.shift d.regular.ctx.wf Z) (graph s)

theorem fill (xs : Assumptions M B Γ Δ) (a : Legal (@M.table) Γ e) :
    ∃ u', Supplies e xs u' := by
  induction xs with
  | nil => exact ⟨_,.nil⟩
  | snoc _ _ r ih =>
    obtain ⟨e',q⟩ := ih
    obtain ⟨T,b,⟨s⟩⟩ := r (q.legal a)
    exact ⟨_,.snoc q b s⟩

theorem interpret (xs : Assumptions M B Γ Δ) (a : Legal (@M.table) Γ e)
    {z} (d : Derivation B Δ z) : ∃ u', Supplies e xs u' ∧ At (@M.table) u' z := by
  obtain ⟨u',q⟩ := xs.fill a
  exact ⟨u',q,(M.result d).2 (q.legal a)⟩

theorem close (xs : Assumptions M B Γ Δ) (a : IsType B Γ A)
    (p : Witness B Δ (xs.raise A)) : Real M B Γ A := by
  intro W e l
  obtain ⟨u',q⟩ := xs.fill l
  obtain ⟨T,d⟩ := (M.result a).2 l
  exact ⟨T,d,Real.atName (M := M) (Real.ofTerm p.typed) p.typed.regular.out (q.legal l) (q.keep d)⟩

/-- Regression on the ordinary extensionality step of 9.1. First supply
pointwise paths, then the weak instance at the extended context. -/
theorem extensionality {f g : Tm sig n m} (s : HasType B Γ f (.pi A P))
    (t : HasType B Γ g (.pi A P))
    (e : Real M B (Γ.snoc A) (.path P f.expand g.expand)) :
    Real M B Γ (.path (.pi A P) f g) := by
  let d := s.regular.out
  let k : IsType B Γ (Real.points A P f g) :=
    .piF d.openPi.1 (.pathF d.openPi.2 s.expand t.expand)
  let first : Assumptions M B Γ (Γ.snoc _) := .snoc .nil k (Real.abstractPi d.openPi.1 e)
  have r := s.wk k
  have q := t.wk k
  simp only [Judgment.sub, Ty.sub] at r q
  let c := Derivation.sigmaF r.expand.regular.out r.expand.fromPoint
  let h := c.weakFunext
  let all := first.snoc h (Uniform.valid c)
  refine all.close (.pathF d s t) ?_
  have b := k.newest.wk h
  have z := h.newest
  have v := r.wk h
  have w := q.wk h
  change HasType _ _ (.var 0) ((Real.needed _ _ _).sub .shift) at z
  change HasType _ _ (.var 1) (((Real.points A P f g).sub .shift).sub .shift) at b
  simp only [Real.needed_sub] at z
  simp only [Real.points_sub] at b
  change Witness _ _ (((Ty.path (.pi A P) f g).sub .shift).sub .shift)
  simp only [Judgment.sub,Ty.sub] at v w ⊢
  exact Real.localExt z.witness v w ⟨_,b.expand⟩

end Assumptions

end
end RSTT.Simplicial.Split.External
