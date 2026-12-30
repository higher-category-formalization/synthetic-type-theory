import TriangulatedModel.ThresholdFaces

open RSTT.Threshold RSTT.Threshold.Simplex

namespace CoordinateExample
universe u
variable (A : Type u) [Lattice A] [BoundedOrder A]

def system : Tests A where
  accepts f := ∃ k, f = fun x => x.atIndex k
  coord k _ _ := ⟨k,rfl⟩
  delete hk _ e := by
    obtain ⟨i,rfl⟩ := e
    exact ⟨_,rfl⟩
  compare f g hf hg := by
    obtain ⟨i,rfl⟩ := hf
    obtain ⟨j,rfl⟩ := hg
    rcases le_total i j with h|h
    · exact Or.inr (fun x => x.decreasing h)
    · exact Or.inl (fun x => x.decreasing h)
  endpoints f h k r := by
    obtain ⟨i,rfl⟩ := h
    dsimp [Simplex.vertex]
    split <;> simp

theorem algebra : (system A).Algebra where
  meet := by
    intro n f g hf hg
    rcases (system A).compare f g hf hg with l|l
    · rw [inf_eq_left.mpr l]
      exact hf
    · rw [inf_eq_right.mpr l]
      exact hg
  join := by
    intro n f g hf hg
    rcases (system A).compare f g hf hg with l|l
    · rw [sup_eq_right.mpr l]
      exact hg
    · rw [sup_eq_left.mpr l]
      exact hf
  bot := by
    intro n
    exact ⟨n+1,funext fun x => (x.last _ (by omega)).symm⟩
  top := ⟨0,funext fun x => x.first.symm⟩

def F (x : Simplex A 2) (z : A) := z ⊓ x.atIndex 1

theorem accepted : (system A).Family (F A) where
  apply i h := (algebra A).meet h ((system A).coord 1 (by decide) (by decide))
  vertex k hk := by
    by_cases e : 1 ≤ k
    · refine ⟨1,?_⟩
      funext x
      simp [F,Simplex.vertex,e]
    · refine ⟨2,?_⟩
      funext x
      simp [F,Simplex.vertex,e,x.last 2 (by decide)]

variable [Nontrivial A]

example (x : Simplex A 2) :
    F A x ⊤ ⊓ x.atIndex 2 ≤ F A x (x.atIndex 2) ∧ F A x (x.atIndex 2) ≤ F A x ⊤ := by
  have e := (system A).unary (algebra A) (accepted A)
    ((system A).coord (n := 2) 2 (by decide) le_rfl)
  exact ⟨e.1 x,e.2 x⟩

example (x : Simplex (Fin 2 × Fin 2) 2) :
    F _ x (x.atIndex 2) = F _ x ⊥ ⊔ (F _ x ⊤ ⊓ x.atIndex 2) :=
  congrFun ((system _).normal (algebra _) (accepted _)
    ((system _).coord (n := 2) 2 (by decide) le_rfl)) x

end CoordinateExample

open CategoryTheory

example {C : Type*} [Category* C] {S : Reflection C}
    {F : Faces S} {P : ℕ → Probe C} {A : Type*} [Lattice A] [BoundedOrder A]
    [Nontrivial A] (R : Readings F P A) (h : R.Basic) (s : ∀ n, (P n).Stable S)
    {n : ℕ} (x : (P n).simplex.obj F.I) :
    ∃ j ≤ n+1, ∀ t, R.read n x t = t.atIndex j :=
  (R.tests h s).coordinate (f := R.read n x) ⟨x,rfl⟩
