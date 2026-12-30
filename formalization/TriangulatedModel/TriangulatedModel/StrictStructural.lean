import TriangulatedModel.StrictEvaluation

/-! # Cubical interpretation of explicit substitutions from empty through termComp -/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

theorem Holds.equal {x y} (h : Holds.{u} (.eq x y)) : x = y := by cases h; rfl

theorem holds_section {G : World.{u}} {A B : Fam G} {x : A.Value} {y : B.Value}
    (e : A = B) (f : HEq x.val y.val) :
    Holds (.eq (.m G A x) (.m G B y)) := by
  subst B
  rw [show x = y from Subtype.ext (eq_of_heq f)]
  constructor

theorem pull_id {X : Cubes.{u}} (A : Family X) : A.pull (𝟙 _) = A :=
  congrArg (Family.mk A.d) (Category.id_comp _)

theorem pull_comp {X Y Z : Cubes.{u}} (A : Family Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (A.pull g).pull f = A.pull (f ≫ g) :=
  congrArg (Family.mk A.d) (Category.assoc f g A.name).symm

theorem check_empty
    : Holds.{u} (.c (run .empty [])) := by
  simp only [run_empty]
  constructor

theorem check_lock {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.c (run .lock [g])) := by
  cases h0; rename_i G
  simp only [run_lock]
  constructor

theorem check_ext {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.c (run .ext [g, a])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext]
  constructor

theorem check_ann {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.c (run .ann [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann]
  constructor

theorem check_id {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.s g g (run .id [g])) := by
  cases h0; rename_i G
  simp only [run_id]
  constructor

theorem check_terminal {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.s g (run .empty []) (run .terminal [g])) := by
  cases h0; rename_i G
  simp only [run_empty, run_terminal]
  constructor

theorem check_compose {g d z f k : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.c z))
    (h3 : Holds (.s g d f))
    (h4 : Holds (.s d z k))
    : Holds (.s g z (run .compose [g, d, z, f, k])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i Z
  cases h3; rename_i F
  cases h4; rename_i K
  simp only [run_compose]
  constructor

theorem check_under {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.s (run .lock [g]) (run .lock [d]) (run .under [g, d, f])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock, run_under]
  constructor

theorem check_key {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.s g (run .lock [g]) (run .key [g])) := by
  cases h0; rename_i G
  simp only [run_lock, run_key]
  constructor

theorem check_drop {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.s (run .ext [g, a]) g (run .drop [g, a])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext, run_drop]
  constructor

theorem check_forget {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.s (run .ann [g, a]) g (run .forget [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, run_forget]
  constructor

theorem check_pull {g d f a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    : Holds (.t g (run .pull [g, d, f, a])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_pull]
  constructor

theorem check_term {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.m d a x))
    : Holds (.m g (run .pull [g, d, f, a]) (run .term [g, d, f, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  cases h4; rename_i X
  simp only [run_pull, run_term]
  constructor

theorem check_var {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.m (run .ext [g, a]) (run .pull [(run .ext [g, a]), g, (run .drop [g, a]), a]) (run .var [g, a])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext, run_pull, run_drop, run_var]
  constructor

theorem check_fresh {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.m (run .lock [(run .ann [g, a])]) (run .pull [(run .lock [(run .ann [g, a])]), (run .lock [g]), (run .under [(run .ann [g, a]), g, (run .forget [g, a])]), a]) (run .fresh [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_lock, run_ann, run_pull, run_under, run_forget, run_fresh]
  constructor

theorem check_pair {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.m g (run .pull [g, d, f, a]) x))
    : Holds (.s g (run .ext [d, a]) (run .pair [g, d, f, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_pull] at h4
  cases h4; rename_i X
  simp only [run_ext, run_pair]
  constructor

theorem check_bind {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    (h4 : Holds (.m (run .lock [g]) (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a]) x))
    : Holds (.s g (run .ann [d, a]) (run .bind [g, d, f, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_lock, run_pull, run_under] at h4
  cases h4; rename_i X
  simp only [run_ann, run_bind]
  constructor

theorem check_leftId {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .compose [g, d, d, f, (run .id [d])]) f) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_compose, run_id]
  rw [Category.comp_id]; constructor

theorem check_rightId {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .compose [g, g, d, (run .id [g]), f]) f) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_compose, run_id]
  rw [Category.id_comp]; constructor

theorem check_assoc {g d f z k w u : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.c z))
    (h4 : Holds (.s d z k))
    (h5 : Holds (.c w))
    (h6 : Holds (.s z w u))
    : Holds (.eq (run .compose [g, z, w, (run .compose [g, d, z, f, k]), u]) (run .compose [g, d, w, f, (run .compose [d, z, w, k, u])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i Z
  cases h4; rename_i K
  cases h5; rename_i W
  cases h6; rename_i U
  simp only [run_compose]
  rw [Category.assoc]; constructor

theorem check_terminalUnique {g f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.s g (run .empty []) f))
    : Holds (.eq f (run .terminal [g])) := by
  cases h0; rename_i G
  simp only [run_empty] at h1
  cases h1; rename_i F
  simp only [run_terminal]
  rw [show F = terminal.from G.obj from terminal.hom_ext _ _]; constructor

theorem check_pullId {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.eq (run .pull [g, g, (run .id [g]), a]) a) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_pull, run_id]
  rw [pull_id]; constructor

theorem check_pullComp {g d f z k a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.c z))
    (h4 : Holds (.s d z k))
    (h5 : Holds (.t z a))
    : Holds (.eq (run .pull [g, d, f, (run .pull [d, z, k, a])]) (run .pull [g, z, (run .compose [g, d, z, f, k]), a])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i Z
  cases h4; rename_i K
  cases h5; rename_i A
  simp only [run_pull, run_compose]
  rw [pull_comp]; constructor

theorem check_termId {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.eq (run .term [g, g, (run .id [g]), a, x]) x) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_term, run_id]
  exact holds_section (pull_id A) (heq_of_eq (Category.id_comp X.val))

theorem check_termComp {g d f z k a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.c z))
    (h4 : Holds (.s d z k))
    (h5 : Holds (.t z a))
    (h6 : Holds (.m z a x))
    : Holds (.eq (run .term [g, d, f, (run .pull [d, z, k, a]), (run .term [d, z, k, a, x])]) (run .term [g, z, (run .compose [g, d, z, f, k]), a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i Z
  cases h4; rename_i K
  cases h5; rename_i A
  cases h6; rename_i X
  simp only [run_term, run_pull, run_compose]
  exact holds_section (pull_comp A F K) (heq_of_eq (Category.assoc F K X.val).symm)

end World
end StrictFlat
end Context
end RSTT.Triangulated
