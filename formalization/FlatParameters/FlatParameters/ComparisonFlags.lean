import FlatParameters.ComparisonLabels

/-! Each gap in a flag admits four coordinated readings in the
next simplex. The inserted coordinate is the only position at
which the two endpoint rows may differ. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Derivation.GluingHorn Threshold Points
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
variable {Γ : Env} {a b p q : List Expr} {u l : Expr}

theorem duplicate (h : Point Γ (a ++ l :: b)) (c : Chain Γ (a ++ l :: b)) :
    Point Γ (a ++ l :: l :: b) ∧ Chain Γ (a ++ l :: l :: b) := by
  have v : Judges Γ l eye := h l (List.mem_append_right _ (List.mem_cons_self ..))
  constructor
  · intro i hi
    apply h
    simp only [List.mem_append,List.mem_cons] at *; grind
  · obtain ⟨s,t,k⟩ := List.pairwise_append.mp c
    refine List.pairwise_append.mpr ⟨s,List.pairwise_cons.mpr ⟨?_,t⟩,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact Above.refl v
      · exact (List.pairwise_cons.mp t).1 _ h
    · intro i hi j hj
      exact k _ hi _ (by simp only [List.mem_cons] at hj ⊢; grind)

theorem appendLow (h : Point Γ a) (c : Chain Γ a) :
    Point Γ (a ++ [.basic .lo]) ∧ Chain Γ (a ++ [.basic .lo]) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with k | k
    · exact h i k
    · obtain rfl := List.mem_singleton.mp k
      exact .basic .lo
  · refine List.pairwise_append.mpr ⟨c,by simp,?_⟩
    intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨_, botLe (h i hi)⟩

def slot (Γ : Env) (p : List Expr) (u l : Expr) :=
  Nonempty (Slots Γ (p.length + 1) p u l)

theorem afterPrefix (m : p.Perm (a ++ b)) (h : Point Γ (a ++ b)) (c : Chain Γ (a ++ b))
    (hu : Point Γ (a ++ u::b)) (cu : Chain Γ (a ++ u::b)) : adjacent (slot Γ p) u b := by
  induction b generalizing a u with
  | nil =>
    have e := appendLow (a:=a) (by rw [List.append_nil] at h; exact h)
      (by rw [List.append_nil] at c; exact c)
    exact slots a [] m e.1 hu e.2 cu
  | cons l b ih =>
    have v := duplicate h c
    refine ⟨slots a (l::b) m v.1 hu v.2 cu, ?_⟩
    obtain ⟨hm,hn⟩ := v
    apply ih (a:=a++[l]) <;> simp only [List.append_assoc,List.singleton_append] <;> assumption

theorem allSlots (m : p.Perm q) (h : Point Γ p) (c : Chain Γ q) :
    adjacent (slot Γ p) (.basic .hi) q := by
  have t := pointPerm h m
  refine afterPrefix (a:=[]) m t c ?_ ?_
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | k
    · exact .basic .hi
    · exact t i k
  · exact List.pairwise_cons.mpr ⟨fun i hi => ⟨_, leTop (t i hi)⟩, c⟩

theorem monoAdjacent {P Q : Expr → Expr → Prop} (f : ∀ i j, P i j → Q i j)
    (h : adjacent P u p) : adjacent Q u p := by
  induction p generalizing u with
  | nil => exact f _ _ h
  | cons i p ih => exact ⟨f _ _ h.1, ih h.2⟩

end RSTT.FlatParameters.Probes.Descent
