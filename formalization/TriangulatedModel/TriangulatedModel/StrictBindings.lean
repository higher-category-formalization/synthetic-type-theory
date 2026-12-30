import TriangulatedModel.StrictStructural

/-! # Cubical interpretation of explicit substitutions from lockTwice through liftAnn -/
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

theorem check_lockTwice {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .lock [(run .lock [g])]) (run .lock [g])) := by
  cases h0; rename_i G
  simp only [run_lock]
  constructor

theorem check_underId {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .under [g, g, (run .id [g])]) (run .id [(run .lock [g])])) := by
  cases h0; rename_i G
  simp only [run_under, run_id, run_lock]
  rw [under_id]; constructor

theorem check_underComp {g d f z k : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.c z))
    (h4 : Holds (.s d z k))
    : Holds (.eq (run .under [g, z, (run .compose [g, d, z, f, k])]) (run .compose [(run .lock [g]), (run .lock [d]), (run .lock [z]), (run .under [g, d, f]), (run .under [d, z, k])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i Z
  cases h4; rename_i K
  simp only [run_under, run_compose, run_lock]
  rw [under_comp F K]; constructor

theorem check_underTwice {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .under [(run .lock [g]), (run .lock [d]), (run .under [g, d, f])]) (run .under [g, d, f])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_under, run_lock]
  rw [under_twice F]; constructor

theorem check_keyNatural {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .compose [g, (run .lock [g]), (run .lock [d]), (run .key [g]), (run .under [g, d, f])]) (run .compose [g, d, (run .lock [d]), f, (run .key [d])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_compose, run_lock, run_key, run_under]
  rw [natural F]; constructor

theorem check_keyLocked {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .key [(run .lock [g])]) (run .id [(run .lock [g])])) := by
  cases h0; rename_i G
  simp only [run_key, run_lock, run_id]
  rw [unit_locked]; constructor

theorem check_underKey {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .under [g, (run .lock [g]), (run .key [g])]) (run .id [(run .lock [g])])) := by
  cases h0; rename_i G
  simp only [run_under, run_lock, run_key, run_id]
  rw [under_key]; constructor

theorem check_dropPair {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.m g (run .pull [g, d, f, a]) x))
    : Holds (.eq (run .compose [g, (run .ext [d, a]), d, (run .pair [g, d, f, a, x]), (run .drop [d, a])]) f) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_pull] at h4
  cases h4; rename_i X
  simp only [run_compose, run_ext, run_pair, run_drop]
  rw [Family.pair_projection]; constructor

theorem check_varPair {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.m g (run .pull [g, d, f, a]) x))
    : Holds (.eq (run .term [g, (run .ext [d, a]), (run .pair [g, d, f, a, x]), (run .pull [(run .ext [d, a]), d, (run .drop [d, a]), a]), (run .var [d, a])]) x) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_pull] at h4
  cases h4; rename_i X
  simp only [run_term, run_ext, run_pair, run_pull, run_drop, run_var]
  apply holds_section
  · rw [pull_comp,Family.pair_projection]
  · exact heq_of_eq (A.pair_coord F X)

theorem check_etaPair {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.eq (run .pair [(run .ext [g, a]), g, (run .drop [g, a]), a, (run .var [g, a])]) (run .id [(run .ext [g, a])])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_pair, run_ext, run_drop, run_var, run_id]
  have e : A.pair A.projection A.var = 𝟙 _ := by
    apply A.square.hom_ext
    · rw [Family.pair_coord,Category.id_comp];rfl
    · rw [Family.pair_projection,Category.id_comp]
  rw [e]; constructor

theorem check_forgetBind {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    (h4 : Holds (.m (run .lock [g]) (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a]) x))
    : Holds (.eq (run .compose [g, (run .ann [d, a]), d, (run .bind [g, d, f, a, x]), (run .forget [d, a])]) f) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_lock, run_pull, run_under] at h4
  cases h4; rename_i X
  simp only [run_compose, run_ann, run_bind, run_forget]
  rw [bind_pop]; constructor

theorem check_freshBind {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    (h4 : Holds (.m (run .lock [g]) (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a]) x))
    : Holds (.eq (run .term [(run .lock [g]), (run .lock [(run .ann [d, a])]), (run .under [g, (run .ann [d, a]), (run .bind [g, d, f, a, x])]), (run .pull [(run .lock [(run .ann [d, a])]), (run .lock [d]), (run .under [(run .ann [d, a]), d, (run .forget [d, a])]), a]), (run .fresh [d, a])]) x) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_lock, run_pull, run_under] at h4
  cases h4; rename_i X
  simp only [run_term, run_lock, run_ann, run_under, run_bind, run_pull, run_forget, run_fresh]
  apply holds_section
  · rw [pull_comp,← under_comp (bind F A X),bind_pop]
  · exact heq_of_eq (bind_fresh F A X)

theorem check_etaBind {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.eq (run .bind [(run .ann [g, a]), g, (run .forget [g, a]), a, (run .fresh [g, a])]) (run .id [(run .ann [g, a])])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_bind, run_ann, run_forget, run_fresh, run_id]
  have e : bind (G.pop A) A (G.fresh A) = 𝟙 _ := by
    apply scope_ext A
    · rw [bind_pop,Category.id_comp]
    · rw [bind_fresh,under_id,Category.id_comp]
  rw [e]; constructor

theorem check_liftSub {g d f a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    : Holds (.s (run .ext [g, (run .pull [g, d, f, a])]) (run .ext [d, a]) (run .liftSub [g, d, f, a])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_ext, run_pull, run_liftSub]
  constructor

theorem check_liftAnn {g d f a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    : Holds (.s (run .ann [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]) (run .ann [d, a]) (run .liftAnn [g, d, f, a])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_ann, run_pull, run_lock, run_under, run_liftAnn]
  constructor

end World
end StrictFlat
end Context
end RSTT.Triangulated
