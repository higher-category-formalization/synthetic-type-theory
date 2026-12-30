import Weighted.Grid

/-!
# The simplex at one filtration step

Read the three rows from left to right in order. They have horizontal
coordinates [0,a], [a,b+e) and [b,m]. The shared pivot is (a,1).
The rank formula gives an inverse on this subset of the grid.
-/
namespace RSTT.Simplicial.Transfer.Weighted.Grid.Index
variable {m k : Nat} (r : Index m)

def dim := m + 1 + r.e

def pivot : Fin (r.dim+1) :=
  ⟨r.a+1,by unfold dim; have := r.ab; have := r.bm; omega⟩

theorem inner : r.pivot.val < r.dim := by
  unfold pivot dim
  have := r.room
  have := r.bm
  dsimp
  omega

def height (i : Nat) := if i ≤ r.a then 0 else if i ≤ r.b+r.e then 1 else 2
def pos (i : Nat) := if i ≤ r.a then i else if i ≤ r.b+r.e then i-1 else i-1-r.e
def rank (x y : Nat) := if y = 0 then x else if y = 1 then x+1 else x+1+r.e

/-- Membership of a vertex in the chosen three rows. -/
def Allowed (x y : Nat) :=
  (y = 0 ∧ x ≤ r.a) ∨ (y = 1 ∧ r.a ≤ x ∧ x < r.b+r.e) ∨ (y = 2 ∧ r.b ≤ x)

theorem allowable (i : Nat) : r.Allowed (r.pos i) (r.height i) := by
  unfold Allowed pos height
  split
  · exact .inl ⟨rfl, by omega⟩
  · split
    · exact .inr (.inl ⟨rfl,by omega,by omega⟩)
    · exact .inr (.inr ⟨rfl,by omega⟩)

theorem find {x y : Nat} (h : r.Allowed x y) :
    r.pos (r.rank x y) = x ∧ r.height (r.rank x y) = y := by
  have := r.ab
  obtain (⟨rfl,l⟩|⟨rfl,l,t⟩|⟨rfl,l⟩) := h
  all_goals constructor <;> unfold rank <;> simp only [pos,height, ↓reduceIte]
  all_goals repeat' first | split
  all_goals omega

theorem locate (i : Nat) : r.rank (r.pos i) (r.height i) = i := by
  unfold pos height rank
  split <;> (try split) <;> simp <;> omega

def x : Arrow r.dim m where
  fn i := ⟨r.pos i.val,by
    have := r.bm
    have := r.ab
    have t : i.val < m+1+r.e+1 := i.isLt
    have := r.bit
    unfold pos
    split <;> (try split) <;> omega⟩
  mono := by
    intro i j h
    apply Fin.le_def.mpr
    have := r.room
    have := r.ab
    have := r.bit
    dsimp
    unfold pos
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

def y : Arrow r.dim 2 where
  fn i := ⟨r.height i.val,by unfold height; split <;> (try split) <;> omega⟩
  mono := by
    intro i j h
    apply Fin.le_def.mpr
    dsimp
    unfold height
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

def image (u : Arrow k r.dim) : Point k m := (r.x.comp u, r.y.comp u)
def face : Map (standard r.dim) (grid m) := ⟨r.image, fun _ _ => rfl⟩

theorem allowed (u : Arrow k r.dim) (i : Fin (k+1)) :
    r.Allowed ((r.image u).1 i).val ((r.image u).2 i).val :=
  r.allowable (u i).val

theorem index (u : Arrow k r.dim) (i : Fin (k+1)) :
    r.rank ((r.image u).1 i).val ((r.image u).2 i).val = (u i).val :=
  r.locate (u i).val

theorem inj (a b : Arrow k r.dim) (h : r.image a = r.image b) : a = b := by
  apply Arrow.ext
  intro i
  apply Fin.ext
  rw [← r.index a i, ← r.index b i, h]

theorem hit (u : Arrow k r.dim) : r.next.test (r.image u) := by
  have l : low (r.a+1) (r.image u) := by
    intro i h
    have t := r.allowed u i
    unfold Allowed at t
    omega
  have t : high r.b (r.image u) := by
    intro i h
    have p := r.allowed u i
    unfold Allowed at p
    omega
  unfold next
  split
  · next e =>
    refine .inr ⟨by have := r.room; omega,l,t,?_⟩
    intro i h
    have p := r.allowed u i
    unfold Allowed at p
    omega
  · exact .inr ⟨l,t⟩

def factor (z : Point k m) (w : r.next.test z) (h : ¬ r.old.test z) :
    {a : Arrow k r.dim // r.image a = z} := by
  have valid (i) : r.Allowed (z.1 i).val (z.2 i).val := by
    obtain ⟨l,p,q,t⟩ := r.bounds w h
    obtain ⟨j,a,b⟩ := t.first
    have left : (z.2 i).val = 1 → r.a ≤ (z.1 i).val := by
      intro y
      rw [← a]
      exact row z (by omega)
    by_cases zero : (z.2 i).val = 0
    · exact .inl ⟨zero,Nat.le_of_lt_succ (l i zero)⟩
    by_cases one : (z.2 i).val = 1
    · exact .inr (.inl ⟨one,left one,q i one⟩)
    have two : (z.2 i).val = 2 := by omega
    exact .inr (.inr ⟨two,p i two⟩)
  let a : Arrow k r.dim := {
    fn := fun i => ⟨r.rank (z.1 i).val (z.2 i).val,by
      unfold rank dim
      split <;> (try split) <;> omega⟩
    mono := by
      intro i j t
      have u := z.1.mono t
      have v := z.2.mono t
      apply Fin.le_def.mpr
      dsimp
      unfold rank
      split <;> (try split) <;> (try split) <;> (try split) <;> omega }
  exact ⟨a,Prod.ext (Arrow.ext fun i => Fin.ext (r.find (valid i)).1)
    (Arrow.ext fun i => Fin.ext (r.find (valid i)).2)⟩

end RSTT.Simplicial.Transfer.Weighted.Grid.Index
