import FinGeometry

/-!
# Two categories of operators on the same colors

An integer is a color. Each output carries a decoration in an abelian group
A, and its color must dominate the sum of the incoming colors. The parameter
q permits all pointed maps when true and only inert maps when false.
-/

namespace RSTT.FinLifts
open CategoryTheory RSTT.Simplicial.Transfer.FinStar
open ClassifyingDiagram ClassifyingDiagram.FinGeometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n m k : ℕ} {q : Prop}

def Allowed (q : Prop) (f : Based n m) := q ∨ Inert f

theorem inert_id (n : ℕ) : Inert (.id n) :=
  fun i _ => ⟨i,rfl,fun _ h => h⟩

theorem Allowed.seq {f : Based n m} {g : Based m k}
    (hf : Allowed q f) (hg : Allowed q g) : Allowed q (f.seq g) := by
  rcases hf with h|a
  · exact .inl h
  rcases hg with h|b
  · exact .inl h
  exact .inr (a.comp b)

theorem Allowed.tail {f : Based n m} {g : Based m k}
    (hf : Allowed q f) (h : Allowed q (f.seq g)) : Allowed q g := by
  rcases hf with h|a
  · exact .inl h
  rcases h with h|b
  · exact .inl h
  right
  intro i hi
  obtain ⟨x,e,u⟩ := b i hi
  refine ⟨f.act x,e,?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := a.onto y
  exact congrArg f.act (u z hy)

theorem allowed_iff (q : Prop) (f : Based n m) :
    Allowed q f ↔ ∀ j : Fin m, Allowed q (f.seq (projection j)) := by
  refine ⟨fun hf j => hf.seq (.inr (projection_inert j)), fun h => ?_⟩
  by_cases e : q
  · exact .inl e
  right
  intro y hy
  cases y using Fin.cases with
  | zero => contradiction
  | succ j =>
    have w := ((h j).resolve_left e) 1 (by decide)
    simpa [Based.seq, FinGeometry.projection] using w

variable {A : Type} [AddCommGroup A]

abbrev Colors (n : ℕ) := Labels ℤ n

theorem monotone (g : Based m k) {a b : Colors m} (h : a ≤ b) :
    push g a ≤ push g b := by
  intro j
  apply Finset.sum_le_sum
  intro i _
  split
  · exact h i
  · exact le_rfl

theorem push_zero (f : Based n m) : push f (0 : Labels A n) = 0 := by
  funext j
  simp [push]

structure ListObj (q : Prop) (A : Type) where
  arity : ℕ
  color : Colors arity

@[ext]
structure Op (X Y : ListObj q A) where
  base : Based X.arity Y.arity
  label : Labels A Y.arity
  allowed : Allowed q base
  bound : push base X.color ≤ Y.color

variable {X Y Z W : ListObj q A}

def Op.id (X : ListObj q A) : Op X X :=
  ⟨.id _, 0, .inr (inert_id _), (push_id _).le⟩

def Op.comp (u : Op X Y) (v : Op Y Z) : Op X Z where
  base := u.base.seq v.base
  label := push v.base u.label + v.label
  allowed := u.allowed.seq v.allowed
  bound := by
    rw [push_seq]
    exact (monotone v.base u.bound).trans v.bound

instance : SmallCategory (ListObj q A) where
  Hom := Op
  id := Op.id
  comp := Op.comp
  id_comp := by
    intro X Y u
    apply Op.ext
    · exact Based.left _
    · simp [Op.comp, Op.id, push_zero]
  comp_id := by
    intro X Y u
    apply Op.ext
    · exact Based.right _
    · simp [Op.comp, Op.id, push_id]
  assoc := by
    intro X Y Z W u v w
    apply Op.ext
    · exact Based.assoc _ _ _
    · simp [Op.comp, push_add, push_seq, add_assoc]

def forget (q : Prop) (A : Type) [AddCommGroup A] : ListObj q A ⥤ Pointed.Size where
  obj X := ⟨X.arity⟩
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Sum of the input colors at each output. -/
abbrev direct (X : ListObj q A) (f : Based X.arity m) : ListObj q A := ⟨m, push f X.color⟩

def lift (X : ListObj q A) {f : Based X.arity m} (h : Allowed q f) :
    X ⟶ direct X f :=
  (⟨f,0,h,le_rfl⟩ : Op X (direct X f))

abbrev atOne (Y : ListObj q A) (j : Fin Y.arity) : ListObj q A := direct Y (projection j)

def proj (Y : ListObj q A) (j : Fin Y.arity) : Y ⟶ atOne Y j :=
  lift _ (.inr (projection_inert j))

omit [AddCommGroup A] in
theorem color_proj (Y : ListObj q A) (j : Fin Y.arity) :
    (atOne Y j).color 0 = Y.color j := projection_action j Y.color

theorem label_proj (u : X ⟶ Y) (j : Fin Y.arity) :
    (u ≫ proj Y j : Op X _).label 0 = (u : Op X Y).label j := by
  change push (projection j) (u : Op X Y).label 0 + 0 = _
  exact (add_zero _).trans (projection_action _ _)

omit [AddCommGroup A] in
/-- Projection detects the order condition, even for a nullary output. -/
theorem bound_iff (X Y : ListObj q A) (f : Based X.arity Y.arity) :
    push f X.color ≤ Y.color ↔
      ∀ j : Fin Y.arity, push (f.seq (projection j)) X.color ≤ (atOne Y j).color := by
  constructor
  · intro h j t
    rw [push_seq]
    exact monotone (projection j) h t
  · intro h j
    have h' := h j 0
    rw [push_seq, projection_action, color_proj] at h'
    exact h'

end
end RSTT.FinLifts
