import Weighted.Attachment

/-!
# Filtering Δ[m] × Δ[2] relative to the generating union

Outside the union a simplex reaches all horizontal vertices, the bottom
row and the top row. Order the new simplices by the last horizontal
coordinate a on the bottom row (increasing), then the first coordinate
b on the top row (decreasing). At each position first allow no middle
vertex at b, then allow it. The middle vertex at a will be the pivot.
-/
namespace RSTT.Simplicial.Transfer.Weighted.Grid

abbrev grid (m : Nat) := times (standard m) (standard 2)
abbrev initial (m : Nat) := (rim m).cross inner
abbrev Point (k m : Nat) := Arrow k m × Arrow k 2
variable {m k : Nat} {z : Point k m}

def low (a : Nat) (z : Point k m) := ∀ i, (z.2 i).val = 0 → (z.1 i).val < a
def high (b : Nat) (z : Point k m) := ∀ i, (z.2 i).val = 2 → b ≤ (z.1 i).val
def mid (b : Nat) (z : Point k m) := ∀ i, (z.2 i).val = 1 → (z.1 i).val < b

def stage (m a : Nat) : Part (grid m) where
  test z := (initial m).test z ∨ low a z
  stable {_ _} f {_} h := Or.imp ((initial m).stable f) (fun h i => h (f i)) h

def cut (m a b : Nat) : Part (grid m) where
  test z := (stage m a).test z ∨ low (a+1) z ∧ high b z
  stable {_ _} f {_} h := Or.imp ((stage m a).stable f)
    (fun h => ⟨fun i => h.1 (f i),fun i => h.2 (f i)⟩) h

def halfway (m a b : Nat) : Part (grid m) where
  test z := (cut m a (b+1)).test z ∨ a < b ∧ low (a+1) z ∧ high b z ∧ mid b z
  stable {_ _} f {_} h := Or.imp ((cut m a (b+1)).stable f)
    (fun h => ⟨h.1,fun i => h.2.1 (f i),fun i => h.2.2.1 (f i),fun i => h.2.2.2 (f i)⟩) h

instance decInitial (z : Point k m) : Decidable ((initial m).test z) := by
  change Decidable (Double.misses z.1 ∨ ∃ i, i ≠ (1 : Fin 3) ∧ ∀ x, z.2 x ≠ i)
  infer_instance

instance decStage (a : Nat) (z : Point k m) : Decidable ((stage m a).test z) := by
  change Decidable ((initial m).test z ∨ low a z)
  unfold low
  infer_instance

instance decCut (a b : Nat) (z : Point k m) : Decidable ((cut m a b).test z) := by
  change Decidable ((stage m a).test z ∨ low (a+1) z ∧ high b z)
  unfold low high
  infer_instance

instance decHalf (a b : Nat) (z : Point k m) : Decidable ((halfway m a b).test z) := by
  change Decidable ((cut m a (b+1)).test z ∨ a < b ∧ low (a+1) z ∧ high b z ∧ mid b z)
  unfold low high mid
  infer_instance

structure Index (m : Nat) where
  a : Nat
  b : Nat
  e : Nat
  ab : a ≤ b
  bm : b ≤ m
  bit : e ≤ 1
  room : a < b+e

def Full (z : Point k m) := ∀ x : Fin (m+1), ∃ i, z.1 i = x
def At (z : Point k m) (u v : Nat) := ∃ i, (z.1 i).val = u ∧ (z.2 i).val = v

theorem row (z : Point k m) {i j : Fin (k+1)} (h : (z.2 i).val < (z.2 j).val) :
    (z.1 i).val ≤ (z.1 j).val := by
  by_cases e : i ≤ j
  · exact z.1.mono e
  · have t := z.2.mono (show j ≤ i by omega)
    omega

theorem full (h : ¬ (initial m).test z) : Full z := by
  intro x
  apply Decidable.byContradiction
  intro e
  exact h (.inl ⟨x,fun i r => e ⟨i,r⟩⟩)

theorem bottom {a : Nat} (l : low (a+1) z) (p : ¬ low a z) : At z a 0 := by
  unfold At
  apply Decidable.byContradiction
  intro e
  apply p
  intro i h
  have t := l i h
  have n : (z.1 i).val ≠ a := fun v => e ⟨i,v,h⟩
  omega

theorem top {b : Nat} (l : high b z) (p : ¬ high (b+1) z) : At z b 2 := by
  unfold At
  apply Decidable.byContradiction
  intro e
  apply p
  intro i h
  have t := l i h
  have n : (z.1 i).val ≠ b := fun v => e ⟨i,v,h⟩
  omega

namespace Index
variable (r : Index m)

def old : Part (grid m) := if r.e = 0 then cut m r.a (r.b+1) else halfway m r.a r.b
def next : Part (grid m) := if r.e = 0 then halfway m r.a r.b else cut m r.a r.b

def dec (z : Point k m) : Decidable (r.old.test z) := by
  unfold old
  split
  · exact decCut _ _ z
  · exact decHalf _ _ z

theorem grows : Below r.old r.next := by
  intro k z h
  unfold old at h
  unfold next
  split
  · next e => rw [ite_eq_left e] at h; exact .inl h
  · next e =>
    rw [ite_eq_right e] at h
    rcases h with (t|⟨l,h⟩)|⟨_,l,h,_⟩
    · exact .inl t
    · exact .inr ⟨l,fun i p => Nat.le_trans (Nat.le_succ _) (h i p)⟩
    · exact .inr ⟨l,h⟩

structure Marks (z : Point k m) : Prop where
  all : Full z
  first : At z r.a 0
  last : At z r.b 2
  middle : r.e = 1 → r.a < r.b → At z r.b 1

theorem missing (h : r.Marks z) : ¬ r.old.test z := by
  obtain ⟨i,a,p⟩ := h.first
  obtain ⟨j,b,q⟩ := h.last
  have no : ¬ (initial m).test z := by
    rintro (⟨x,t⟩|⟨x,d,t⟩)
    · obtain ⟨u,v⟩ := h.all x
      exact t u v
    · have e : x = 0 ∨ x = 2 := (show ∀ x : Fin 3, x ≠ 1 → x = 0 ∨ x = 2 by decide) x d
      rcases e with rfl|rfl
      · exact t i (Fin.ext p)
      · exact t j (Fin.ext q)
  have c : ¬ (cut m r.a (r.b+1)).test z := by
    rintro ((v|l)|⟨_,w⟩)
    · exact no v
    · exact (Nat.lt_irrefl r.a) (a ▸ l i p)
    · have t := w j q
      omega
  unfold old
  split
  · exact c
  · next e =>
    rintro (v|⟨d,_,_,u⟩)
    · exact c v
    · obtain ⟨w,hb,ht⟩ := h.middle (by have := r.bit; omega) d
      have t := u w ht
      omega

theorem bounds (w : r.next.test z) (h : ¬ r.old.test z) :
    low (r.a+1) z ∧ high r.b z ∧ mid (r.b+r.e) z ∧ r.Marks z := by
  have no : ¬ (cut m r.a (r.b+1)).test z := by
    intro t
    apply h
    unfold old
    split
    · exact t
    · exact .inl t
  have lo : ¬ low r.a z := fun t => no (.inl (.inr t))
  have f := full (z := z) (fun t => no (.inl (.inl t)))
  unfold next at w
  split at w
  · next e =>
    obtain ⟨_,l,t,u⟩ := Or.resolve_left w no
    exact ⟨l,t,by rw [e]; exact u,f,bottom l lo,top t (fun a => no (.inr ⟨l,a⟩)),
      fun v => False.elim (by omega)⟩
  · next e =>
    obtain ⟨l,t⟩ := Or.resolve_left w (fun a => no (.inl a))
    have p := top t (fun a => no (.inr ⟨l,a⟩))
    obtain ⟨j,b,q⟩ := p
    have u (i) (a : (z.2 i).val = 1) : (z.1 i).val ≤ r.b := by
      rw [← b]
      exact row z (by omega)
    refine ⟨l,t,fun i a => by have := u i a; omega,f,bottom l lo,⟨j,b,q⟩,?_⟩
    intro _ d
    unfold At
    apply Decidable.byContradiction
    intro v
    apply h
    rw [old, ite_eq_right e]
    refine .inr ⟨d,l,t,?_⟩
    intro i a
    have x := u i a
    have y : (z.1 i).val ≠ r.b := fun q => v ⟨i,q,a⟩
    omega

end Index
end RSTT.Simplicial.Transfer.Weighted.Grid
