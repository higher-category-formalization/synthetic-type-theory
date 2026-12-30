import TriangulatedModel.StrictStructural

/-! # Cubical interpretation of explicit substitutions from dropInclude through boxAt -/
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

theorem check_dropInclude {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.eq (run .compose [(run .ann [g, a]), (run .ext [g, (run .box [g, a])]), g, (run .includeAt [g, a]), (run .drop [g, (run .box [g, a])])]) (run .forget [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_compose, run_ann, run_ext, run_box, run_includeAt, run_drop, run_forget]
  rw [drop_include]; constructor

theorem check_pairComp {g d f z k a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.c z))
    (h4 : Holds (.s d z k))
    (h5 : Holds (.t z a))
    (h6 : Holds (.m d (run .pull [d, z, k, a]) x))
    : Holds (.eq (run .compose [g, d, (run .ext [z, a]), f, (run .pair [d, z, k, a, x])]) (run .pair [g, z, (run .compose [g, d, z, f, k]), a, (run .term [g, d, f, (run .pull [d, z, k, a]), x])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i Z
  cases h4; rename_i K
  cases h5; rename_i A
  simp only [run_pull] at h6
  cases h6; rename_i X
  simp only [run_compose, run_ext, run_pair, run_term, run_pull]
  let v : (A.pull (F ≫ K)).Value :=
    ⟨F ≫ X.val,(substitute X F).2.trans (Category.assoc _ _ _).symm⟩
  have e : Value.m G _ (substitute X F) = Value.m G _ v :=
    (holds_section (G := G) (x := substitute X F) (y := v) (pull_comp A F K) (HEq.rfl)).equal
  have k : F ≫ A.pair K X = A.pair (F ≫ K) v := by
    apply A.square.hom_ext
    · rw [Category.assoc,Family.pair_coord,Family.pair_coord]
    · rw [Category.assoc,Family.pair_projection,Family.pair_projection]
  rw [e,run_pair,k];constructor

theorem check_graphPair {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.eq (run .graph [g, a, x]) (run .pair [g, g, (run .id [g]), a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_graph, run_id]
  let v : (A.pull (𝟙 G.obj)).Value := ⟨X.val,X.2.trans (Category.id_comp _).symm⟩
  have e : Value.m G A X = Value.m G _ v :=
    (holds_section (G := G) (x := X) (y := v) (pull_id A).symm (HEq.rfl)).equal
  have k : A.graph X = A.pair (𝟙 G.obj) v := by
    apply A.square.hom_ext
    · rw [Family.graph_coord,Family.pair_coord]
    · rw [Family.graph_projection,Family.pair_projection]
  rw [e,run_pair,k];constructor

theorem check_raiseDrop {g d f a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    : Holds (.eq (run .compose [(run .ext [g, (run .pull [g, d, f, a])]), (run .ext [d, a]), d, (run .liftSub [g, d, f, a]), (run .drop [d, a])]) (run .compose [(run .ext [g, (run .pull [g, d, f, a])]), g, d, (run .drop [g, (run .pull [g, d, f, a])]), f])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_compose, run_ext, run_pull, run_liftSub, run_drop]
  rw [Family.lift_projection];constructor

theorem check_raiseForget {g d f a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    : Holds (.eq (run .compose [(run .ann [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]), (run .ann [d, a]), d, (run .liftAnn [g, d, f, a]), (run .forget [d, a])]) (run .compose [(run .ann [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]), g, d, (run .forget [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]), f])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_compose, run_ann, run_pull, run_lock, run_under, run_liftAnn, run_forget]
  rw [lift_pop];constructor

theorem check_lamPull {g d f a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.t (run .ext [d, a]) c))
    (h5 : Holds (.m (run .ext [d, a]) c v))
    : Holds (.eq (run .lam [g, (run .pull [g, d, f, a]), (run .pull [(run .ext [g, (run .pull [g, d, f, a])]), (run .ext [d, a]), (run .liftSub [g, d, f, a]), c]), (run .term [(run .ext [g, (run .pull [g, d, f, a])]), (run .ext [d, a]), (run .liftSub [g, d, f, a]), c, v])]) (run .term [g, d, f, (run .pi [d, a, c]), (run .lam [d, a, c, v])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_ext] at h4
  cases h4; rename_i C
  simp only [run_ext] at h5
  cases h5; rename_i V
  simp only [run_lam, run_pull, run_ext, run_liftSub, run_term, run_pi]
  apply holds_section
  · exact A.pi_pull C F
  · exact heq_of_eq (congrArg Subtype.val (A.lam_pull C V F))

theorem check_modalLamPull {g d f a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    (h4 : Holds (.t (run .ann [d, a]) c))
    (h5 : Holds (.m (run .ann [d, a]) c v))
    : Holds (.eq (run .modalLam [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a]), (run .pull [(run .ann [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]), (run .ann [d, a]), (run .liftAnn [g, d, f, a]), c]), (run .term [(run .ann [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]), (run .ann [d, a]), (run .liftAnn [g, d, f, a]), c, v])]) (run .term [g, d, f, (run .modalPi [d, a, c]), (run .modalLam [d, a, c, v])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_ann] at h4
  cases h4; rename_i C
  simp only [run_ann] at h5
  cases h5; rename_i V
  simp only [run_modalLam, run_pull, run_lock, run_under, run_ann, run_liftAnn, run_term, run_modalPi]
  apply holds_section
  · exact D.product_pull A C F
  · exact heq_of_eq (D.abstraction_pull A C F V)

theorem check_boxAt {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.m (run .lock [g]) a x))
    : Holds (.eq (run .compose [g, (run .ann [g, a]), (run .ext [g, (run .box [g, a])]), (run .bind [g, g, (run .id [g]), a, x]), (run .includeAt [g, a])]) (run .graph [g, (run .box [g, a]), (run .introBox [g, a, x])])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_lock] at h2
  cases h2; rename_i X
  simp only [run_ann, run_ext, run_box, run_id, run_includeAt, run_graph, run_introBox]
  have e : Value.m G.lock A X = Value.m G.lock _ (G.idArg A X) := by
    apply Holds.equal
    apply holds_section
    · rw [under_id,pull_id]
    · rfl
  rw [e,run_bind,run_compose,box_at];constructor

end World
end StrictFlat
end Context
end RSTT.Triangulated
