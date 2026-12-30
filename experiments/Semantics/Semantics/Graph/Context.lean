import Semantics.Graph.Substitution

/-!
# Two related assignments to a dependent telescope

The left and right stores need not be literally equal. The relation
interpreting each declaration agrees over the two prefixes. This is also
the invariant used for arbitrary suffixes in (*).
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

def Fits {m : Nat} (ρ : M.Env n) (γ δ : Store M G m) : Ctx S n m → Prop
  | .nil => True
  | .snoc Γ A => Fits ρ (tail γ) (tail δ) Γ ∧ Good ρ (tail γ) (tail δ) A ∧
      rel ρ (tail γ) A (γ 0) (δ 0)

def Context {m : Nat} (ρ : M.Env n) (G : Ground.{v}) : Ctx S n m → Prop
  | .nil => True
  | .snoc Γ A => Context ρ G Γ ∧
      ∀ γ δ : Store M G _, Fits ρ γ δ Γ → Good ρ γ δ A

variable {B : Base T n} {Γ : Ctx S n m} {ρ : M.Env n} {γ δ : Store M G m}
  {A : Ty S n m} {z : Judgment S n m}

theorem fits_ps (ρ : M.Env k) (σ : PSub S n k) (γ δ : Store M G m) (Γ : Ctx S n m) :
    Fits ρ γ δ (Γ.ps σ) = Fits (M.pull ρ σ) γ δ Γ := by
  induction Γ <;> simp only [Ctx.ps, Fits, rel_ps, good_ps, *]

theorem Fits.flip (h : Fits ρ γ δ Γ) : Fits ρ δ γ Γ := by
  induction Γ with
  | nil => trivial
  | snoc Γ A ih =>
    refine ⟨ih h.1, h.2.1.flip, ?_⟩
    rw [← h.2.1.same]
    exact h.2.1.per.symm h.2.2

theorem Fits.ll (h : Fits ρ γ δ Γ) : Fits ρ γ γ Γ := by
  induction Γ with
  | nil => trivial
  | snoc Γ A ih => exact ⟨ih h.1, h.2.1.ll, h.2.1.per.ll h.2.2⟩

theorem Fits.lookup (h : Fits ρ γ δ Γ) (x : Fin m) :
    Good ρ γ δ (Γ.lookup x) ∧ rel ρ γ (Γ.lookup x) (γ x) (δ x) := by
  induction Γ with
  | nil => exact Fin.elim0 x
  | snoc Γ A ih =>
    cases x using Fin.cases with
    | zero =>
      change Good _ _ _ (A.sub TSub.shift) ∧ rel _ _ (A.sub TSub.shift) _ _
      rw [good_sub, rel_sub]
      exact h.2
    | succ i =>
      change Good _ _ _ ((Γ.lookup i).sub TSub.shift) ∧ rel _ _ ((Γ.lookup i).sub TSub.shift) _ _
      rw [good_sub, rel_sub]
      exact ih h.1 i

theorem over_fits {Θ : Ctx S n l} {X : Ctx S n k} {Y : Ctx S n j}
    {σ : TSub S n m l} {f : TSub S n k j} (d : Over Γ Θ σ X Y f)
    (h : ∀ α β : Store M G l, Fits ρ α β Θ → Fits ρ (pullTerms ρ α σ) (pullTerms ρ β σ) Γ)
    (α β : Store M G j) (w : Fits ρ α β Y) :
    Fits ρ (pullTerms ρ α f) (pullTerms ρ β f) X := by
  induction d with
  | nil => exact h _ _ w
  | snoc d A ih =>
    obtain ⟨hw, ha, he⟩ := w
    rw [good_sub] at ha
    rw [rel_sub] at he
    rw [← push_tail α, ← push_tail β, pullTerms_lift, pullTerms_lift]
    exact ⟨ih _ _ hw, ha, he⟩

structure Valid (B : Base T n) (Γ : Ctx S n m) (ρ : M.Env n) (γ δ : Store M G m) : Prop where
  points : M.Assigns B.cube ρ
  faces : M.Satisfies ρ B.faces
  ctx : Fits ρ γ δ Γ

theorem Valid.ll (w : Valid B Γ ρ γ δ) : Valid B Γ ρ γ γ := ⟨w.points, w.faces, w.ctx.ll⟩
theorem Valid.flip (w : Valid B Γ ρ γ δ) : Valid B Γ ρ δ γ := ⟨w.points, w.faces, w.ctx.flip⟩

theorem Valid.holds (w : Valid B Γ ρ γ δ) (ok : M.Models T) {p : Tope S n}
    (d : Holds B p) : M.test ρ p :=
  ok.sound d.proof w.points w.faces

theorem Valid.add (w : Valid B Γ ρ γ δ) {p : Tope S n} (h : M.test ρ p) :
    Valid (B.add p) Γ ρ γ δ :=
  ⟨w.points, w.faces.cons h, w.ctx⟩

theorem Valid.extend (w : Valid B Γ ρ γ δ) (h : Good ρ γ δ A) {x y : Obs M G}
    (e : rel ρ γ A x y) : Valid B (Γ.snoc A) ρ (push γ x) (push δ y) :=
  ⟨w.points, w.faces, w.ctx, h, e⟩

theorem Valid.up (w : Valid B Γ ρ γ δ) {x : Val M.Carrier} (h : M.Sorted I x) :
    Valid (B.up I) (Γ.ps .weaken) (push ρ x) γ δ := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact w.points i
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (M.test_subst _ _ _).mpr (w.faces q hq)
  · rw [fits_ps, pull_weaken]
    exact w.ctx

theorem Valid.over (w : Valid B Γ ρ γ δ) {ψ : Shape I} {x : Val M.Carrier}
    (h : M.Contains ψ x) : Valid (B.over ψ) (Γ.ps .weaken) (push ρ x) γ δ :=
  (w.up h.1).add ((M.test_subst _ _ _).mpr h.2)

def Result (ρ : M.Env n) (γ δ : Store M G m) (Γ : Ctx S n m) : Judgment S n m → Prop
  | .ctx => Context ρ G Γ
  | .ty A => Good ρ γ δ A
  | .tm a A => Good ρ γ δ A ∧ rel ρ γ A (term ρ γ a) (term ρ δ a)
  | .te A C => Good ρ γ δ A ∧ Good ρ γ δ C ∧ rel ρ γ A = rel ρ γ C
  | .eq a b A => Good ρ γ δ A ∧ rel ρ γ A (term ρ γ a) (term ρ δ b)

end
end RSTT.Semantics.Graph
