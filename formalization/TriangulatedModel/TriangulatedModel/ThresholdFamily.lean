module

public import TriangulatedModel.Threshold

@[expose] public section
/-! Evaluate a family of unary interval functions at an interval
term on a simplex. The vertex calculation uses only the endpoint
dichotomy of the argument and the classification in dimension one. -/

namespace RSTT.Threshold.Tests
open Simplex
universe u
variable {A : Type u} [Lattice A] [BoundedOrder A]
    (T : Tests A) {n : ℕ}

/-- Usual closure of the interval-valued terms used below. -/
structure Algebra : Prop where
  meet : ∀ {n : ℕ} {f g : Simplex A n → A}, T.accepts f → T.accepts g → T.accepts (f ⊓ g)
  join : ∀ {n : ℕ} {f g : Simplex A n → A}, T.accepts f → T.accepts g → T.accepts (f ⊔ g)
  bot : ∀ {n : ℕ}, T.accepts (⊥ : Simplex A n → A)
  top : ∀ {n : ℕ}, T.accepts (⊤ : Simplex A n → A)

/-- The application and vertex restriction clauses for a family.
The second test is a unary function on Δ¹ at each vertex of Δⁿ. -/
structure Family (F : Simplex A n → A → A) : Prop where
  apply : ∀ i, T.accepts i → T.accepts (fun x => F x (i x))
  vertex : ∀ k (hk : k ≤ n), T.accepts
    (fun z : Simplex A 1 => F (Simplex.vertex k hk) (z.atIndex 1))

variable [Nontrivial A] {F : Simplex A n → A → A} {i : Simplex A n → A}

theorem monotone {f : Simplex A n → A} (h : T.accepts f)
    (x y : Simplex A n) (r : ∀ k, x.atIndex k ≤ y.atIndex k) : f x ≤ f y := by
  obtain ⟨j,_,e⟩ := T.coordinate h
  rw [e,e]
  exact r j

theorem ordered {f : A → A} (h : T.accepts (fun z : Simplex A 1 => f (z.atIndex 1))) :
    f ⊥ ≤ f ⊤ := by
  have h' := T.monotone h (vertex 0 (by decide)) (vertex 1 le_rfl) (by
    intro j
    by_cases t : j ≤ 1
    · simp [Simplex.vertex,t]
    · simp [Simplex.vertex,t,show j ≠ 0 by omega])
  simpa [Simplex.vertex] using h'

def low (F : Simplex A n → A → A) := fun x => F x ⊥
def high (F : Simplex A n → A → A) := fun x => F x ⊤
def evaluate (F : Simplex A n → A → A) (i : Simplex A n → A) := fun x => F x (i x)

theorem endpoints_le (a : T.Algebra) (h : T.Family F) : low F ≤ high F := by
  refine T.le_of_vertices (h.apply _ a.bot) (h.apply _ a.top) ?_
  exact fun k hk => T.ordered (h.vertex k hk)

theorem normal (a : T.Algebra) (h : T.Family F) (v : T.accepts i) :
    evaluate F i = low F ⊔ (high F ⊓ i) := by
  apply T.determined (h.apply i v) (a.join (h.apply _ a.bot) (a.meet (h.apply _ a.top) v))
  intro k hk
  let x : Simplex A n := Simplex.vertex k hk
  change F x (i x) = F x ⊥ ⊔ (F x ⊤ ⊓ i x)
  rcases T.endpoints i v k hk with b | b
  · change i x = ⊥ at b
    rw [b,inf_bot_eq,sup_bot_eq]
  · change i x = ⊤ at b
    rw [b,inf_top_eq,sup_eq_right.mpr (T.ordered (h.vertex k hk))]

theorem unary (a : T.Algebra) (h : T.Family F) (v : T.accepts i) :
    high F ⊓ i ≤ evaluate F i ∧ evaluate F i ≤ high F := by
  rw [T.normal a h v]
  exact ⟨le_sup_right,sup_le (T.endpoints_le a h) inf_le_left⟩

theorem endpoint_detection {G : Simplex A n → A → A}
    (a : T.Algebra) (h : T.Family F) (g : T.Family G)
    (s : low F = low G) (t : high F = high G) (v : T.accepts i) :
    evaluate F i = evaluate G i := by
  rw [T.normal a h v,T.normal a g v,s,t]

end RSTT.Threshold.Tests
end
