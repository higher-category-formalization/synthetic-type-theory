import Weighted.Rows

/-!
# Identifying the attaching horn

On a cell, the simplices missing from the old stage hit every vertex
except possibly the pivot. The explicit rank calculation also handles
degenerate simplices and the limiting case a = b.
-/
namespace RSTT.Simplicial.Transfer.Weighted.Grid.Index
variable {m k : Nat} (r : Index m) (u : Arrow k r.dim)

def Complete := ∀ v : Fin (r.dim+1), v ≠ r.pivot → ∃ i, u i = v

theorem occur (h : r.Complete u) {x y : Nat} (h₀ : x ≤ m) (t : r.Allowed x y)
    (p : y = 1 → x ≠ r.a) : At (r.image u) x y := by
  let v : Fin (r.dim+1) := ⟨r.rank x y,by
    unfold rank dim
    split <;> (try split) <;> omega⟩
  have a : v ≠ r.pivot := by
    have := r.ab
    have := r.room
    intro e
    have b : r.rank x y = r.a+1 := congrArg Fin.val e
    rcases t with ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
    · change x = r.a+1 at b
      omega
    · change x+1 = r.a+1 at b
      exact p rfl (by omega)
    · change x+1+r.e = r.a+1 at b
      omega
  obtain ⟨i,d⟩ := h v a
  refine ⟨i,?_⟩
  change r.pos (u i).val = x ∧ r.height (u i).val = y
  rw [d]
  exact r.find t

theorem marks (h : r.Complete u) : r.Marks (r.image u) := by
  have := r.ab
  have := r.bm
  constructor
  · intro x
    have t : ∃ y, r.Allowed x.val y ∧ (y = 1 → x.val ≠ r.a) := by
      unfold Allowed
      by_cases a : x.val ≤ r.a
      · exact ⟨0,.inl ⟨rfl,a⟩,by omega⟩
      by_cases b : x.val < r.b
      · exact ⟨1,.inr (.inl ⟨rfl,by omega,by omega⟩),by omega⟩
      · exact ⟨2,.inr (.inr ⟨rfl,by omega⟩),by omega⟩
    obtain ⟨y,w,p⟩ := t
    obtain ⟨i,l,_⟩ := r.occur u h (by omega) w p
    exact ⟨i,Fin.ext l⟩
  · exact r.occur u h (by omega) (.inl ⟨rfl,Nat.le_refl _⟩) (by omega)
  · exact r.occur u h r.bm (.inr (.inr ⟨rfl,Nat.le_refl _⟩)) (by omega)
  · intro e t
    exact r.occur u h r.bm (.inr (.inl ⟨rfl,r.ab,by omega⟩)) (by omega)

/-- The only possible repeated horizontal positions are a and b.
Use the recorded row there, and horizontal surjectivity everywhere else. -/
theorem required (h : r.Marks (r.image u)) {v : Fin (r.dim+1)} (p : v ≠ r.pivot) :
    At (r.image u) (r.pos v.val) (r.height v.val) := by
  have t := r.allowable v.val
  have pv : r.height v.val = 1 → r.pos v.val ≠ r.a := by
    intro a b
    have e := r.locate v.val
    rw [a, b] at e
    exact p (Fin.ext e.symm)
  have bm := r.bm
  have ab := r.ab
  have bit := r.bit
  by_cases x : r.pos v.val = r.a ∧ r.height v.val = 0
  · rw [x.1,x.2]
    exact h.first
  by_cases y : r.pos v.val = r.b ∧ r.height v.val = 2
  · rw [y.1,y.2]
    exact h.last
  by_cases z : r.pos v.val = r.b ∧ r.height v.val = 1
  · have u : r.a < r.b := by
      have := pv z.2
      omega
    have d : r.e = 1 := by
      rcases t with ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ <;> omega
    rw [z.1,z.2]
    exact h.middle d u
  obtain ⟨i,l⟩ := h.all (r.x v)
  have d : ((r.image u).1 i).val = r.pos v.val := congrArg Fin.val l
  refine ⟨i,d,?_⟩
  have w := r.allowed u i
  rcases t with ⟨t₀,t₁⟩|⟨t₀,t₁,t₂⟩|⟨t₀,t₁⟩
  · have := (show r.pos v.val ≠ r.a from fun h => x ⟨h,t₀⟩)
    rcases w with ⟨p,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;> omega
  · have := pv t₀
    have := (show r.pos v.val ≠ r.b from fun h => z ⟨h,t₀⟩)
    rcases w with ⟨_,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;> omega
  · have := (show r.pos v.val ≠ r.b from fun h => y ⟨h,t₀⟩)
    rcases w with ⟨_,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;> omega

theorem complete (h : r.Marks (r.image u)) : r.Complete u := by
  intro v p
  obtain ⟨i,a,b⟩ := r.required u h p
  refine ⟨i,Fin.ext ?_⟩
  rw [← r.index u i,a,b,r.locate]

theorem meet : r.old.test (r.image u) ↔ (hornPart r.pivot).test u := by
  constructor
  · intro h
    change ∃ v, v ≠ r.pivot ∧ ∀ i, u i ≠ v
    apply Decidable.byContradiction
    intro p
    apply r.missing _ h
    apply r.marks
    intro v d
    apply Decidable.byContradiction
    intro q
    exact p ⟨v,d,fun i e => q ⟨i,e⟩⟩
  · rintro ⟨v,d,g⟩
    letI := r.dec (r.image u)
    apply Decidable.byContradiction
    intro h
    have t := (r.bounds (r.hit u) h).2.2.2
    obtain ⟨i,e⟩ := r.complete u t v d
    exact g i e

def cell : Cell r.old r.next r.pivot where
  lo := Nat.succ_pos _
  hi := r.inner
  le := r.grows
  decide := r.dec
  face := r.face
  inj := r.inj
  hit := r.hit
  meet := r.meet
  factor := r.factor

end RSTT.Simplicial.Transfer.Weighted.Grid.Index
