import TriangulatedModel.StrictStructural

/-! # Cubical interpretation of explicit substitutions from box through modalPiPull -/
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

private theorem box_locked (G : World.{u}) (A : Fam G.lock) :
    run .box [.c G.lock, .t G.lock A] = .t G.lock (G.lock.boxTy A (G.choice A)) :=
  run_box G.lock A

theorem check_box {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.t g (run .box [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_box]
  constructor

theorem check_introBox {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.m (run .lock [g]) a x))
    : Holds (.m g (run .box [g, a]) (run .introBox [g, a, x])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_lock] at h2
  cases h2; rename_i X
  simp only [run_box, run_introBox]
  constructor

theorem check_boxPull {g d f a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    : Holds (.eq (run .box [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]) (run .pull [g, d, f, (run .box [d, a])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_box, run_pull, run_lock, run_under]
  erw [D.boxTy_pull A (D.choice A) F]; constructor

theorem check_introPull {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    (h4 : Holds (.m (run .lock [d]) a x))
    : Holds (.eq (run .introBox [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a]), (run .term [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a, x])]) (run .term [g, d, f, (run .box [d, a]), (run .introBox [d, a, x])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_lock] at h4
  cases h4; rename_i X
  simp only [run_introBox, run_pull, run_lock, run_under, run_term, run_box]
  exact holds_section (D.boxTy_pull A (D.choice A) F) (heq_of_eq (D.promote_pull A (D.choice A) F X))

theorem check_includeAt {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.s (run .ann [g, a]) (run .ext [g, (run .box [g, a])]) (run .includeAt [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, run_ext, run_box, run_includeAt]
  constructor

theorem check_recBox {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ext [g, (run .box [g, a])]) c))
    (h3 : Holds (.m (run .ann [g, a]) (run .pull [(run .ann [g, a]), (run .ext [g, (run .box [g, a])]), (run .includeAt [g, a]), c]) v))
    : Holds (.m (run .ext [g, (run .box [g, a])]) c (run .recBox [g, a, c, v])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ext, run_box] at h2
  cases h2; rename_i C
  simp only [run_ann, run_pull, run_ext, run_box, run_includeAt] at h3
  cases h3; rename_i V
  simp only [run_ext, run_box, run_recBox]
  constructor

theorem check_recBoxBeta {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ext [g, (run .box [g, a])]) c))
    (h3 : Holds (.m (run .ann [g, a]) (run .pull [(run .ann [g, a]), (run .ext [g, (run .box [g, a])]), (run .includeAt [g, a]), c]) v))
    : Holds (.eq (run .term [(run .ann [g, a]), (run .ext [g, (run .box [g, a])]), (run .includeAt [g, a]), c, (run .recBox [g, a, c, v])]) v) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ext, run_box] at h2
  cases h2; rename_i C
  simp only [run_ann, run_pull, run_ext, run_box, run_includeAt] at h3
  cases h3; rename_i V
  simp only [run_term, run_ann, run_ext, run_box, run_includeAt, run_recBox]
  rw [recBox_beta]; constructor

theorem check_includeLocked {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.s (run .ann [g, a]) (run .ann [g, (run .box [(run .lock [g]), a])]) (run .includeLocked [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, box_locked, run_lock, run_includeLocked]
  constructor

theorem check_recLocked {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ann [g, (run .box [(run .lock [g]), a])]) c))
    (h3 : Holds (.m (run .ann [g, a]) (run .pull [(run .ann [g, a]), (run .ann [g, (run .box [(run .lock [g]), a])]), (run .includeLocked [g, a]), c]) v))
    : Holds (.m (run .ann [g, (run .box [(run .lock [g]), a])]) c (run .recLocked [g, a, c, v])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, box_locked, run_lock] at h2
  cases h2; rename_i C
  simp only [run_ann, run_pull, box_locked, run_lock, run_includeLocked] at h3
  cases h3; rename_i V
  simp only [run_ann, box_locked, run_lock, run_recLocked]
  constructor

theorem check_recLockedBeta {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ann [g, (run .box [(run .lock [g]), a])]) c))
    (h3 : Holds (.m (run .ann [g, a]) (run .pull [(run .ann [g, a]), (run .ann [g, (run .box [(run .lock [g]), a])]), (run .includeLocked [g, a]), c]) v))
    : Holds (.eq (run .term [(run .ann [g, a]), (run .ann [g, (run .box [(run .lock [g]), a])]), (run .includeLocked [g, a]), c, (run .recLocked [g, a, c, v])]) v) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, box_locked, run_lock] at h2
  cases h2; rename_i C
  simp only [run_ann, run_pull, box_locked, run_lock, run_includeLocked] at h3
  cases h3; rename_i V
  simp only [run_term, run_ann, box_locked, run_lock, run_includeLocked, run_recLocked]
  rw [recLocked_beta]; constructor

theorem check_pi {g a c : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    : Holds (.t g (run .pi [g, a, c])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_pi]
  constructor

theorem check_lam {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m (run .ext [g, a]) c v))
    : Holds (.m g (run .pi [g, a, c]) (run .lam [g, a, c, v])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_ext] at h3
  cases h3; rename_i V
  simp only [run_pi, run_lam]
  constructor

theorem check_app {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g (run .pi [g, a, c]) v))
    : Holds (.m (run .ext [g, a]) c (run .app [g, a, c, v])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_pi] at h3
  cases h3; rename_i V
  simp only [run_ext, run_app]
  constructor

theorem check_piBeta {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m (run .ext [g, a]) c v))
    : Holds (.eq (run .app [g, a, c, (run .lam [g, a, c, v])]) v) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_ext] at h3
  cases h3; rename_i V
  simp only [run_app, run_lam]
  rw [Family.beta]; constructor

theorem check_piEta {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g (run .pi [g, a, c]) v))
    : Holds (.eq (run .lam [g, a, c, (run .app [g, a, c, v])]) v) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_pi] at h3
  cases h3; rename_i V
  simp only [run_lam, run_app]
  rw [Family.eta]; constructor

theorem check_piPull {g d f a c : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.t (run .ext [d, a]) c))
    : Holds (.eq (run .pi [g, (run .pull [g, d, f, a]), (run .pull [(run .ext [g, (run .pull [g, d, f, a])]), (run .ext [d, a]), (run .liftSub [g, d, f, a]), c])]) (run .pull [g, d, f, (run .pi [d, a, c])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_ext] at h4
  cases h4; rename_i C
  simp only [run_pi, run_pull, run_ext, run_liftSub]
  rw [Family.pi_pull]; constructor

theorem check_modalPi {g a c : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ann [g, a]) c))
    : Holds (.t g (run .modalPi [g, a, c])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann] at h2
  cases h2; rename_i C
  simp only [run_modalPi]
  constructor

theorem check_modalLam {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ann [g, a]) c))
    (h3 : Holds (.m (run .ann [g, a]) c v))
    : Holds (.m g (run .modalPi [g, a, c]) (run .modalLam [g, a, c, v])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann] at h2
  cases h2; rename_i C
  simp only [run_ann] at h3
  cases h3; rename_i V
  simp only [run_modalPi, run_modalLam]
  constructor

theorem check_modalOpen {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ann [g, a]) c))
    (h3 : Holds (.m g (run .modalPi [g, a, c]) v))
    : Holds (.m (run .ann [g, a]) c (run .modalOpen [g, a, c, v])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann] at h2
  cases h2; rename_i C
  simp only [run_modalPi] at h3
  cases h3; rename_i V
  simp only [run_ann, run_modalOpen]
  constructor

theorem check_modalPiBeta {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ann [g, a]) c))
    (h3 : Holds (.m (run .ann [g, a]) c v))
    : Holds (.eq (run .modalOpen [g, a, c, (run .modalLam [g, a, c, v])]) v) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann] at h2
  cases h2; rename_i C
  simp only [run_ann] at h3
  cases h3; rename_i V
  simp only [run_modalOpen, run_modalLam]
  rw [beta]; constructor

theorem check_modalPiEta {g a c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    (h2 : Holds (.t (run .ann [g, a]) c))
    (h3 : Holds (.m g (run .modalPi [g, a, c]) v))
    : Holds (.eq (run .modalLam [g, a, c, (run .modalOpen [g, a, c, v])]) v) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann] at h2
  cases h2; rename_i C
  simp only [run_modalPi] at h3
  cases h3; rename_i V
  simp only [run_modalLam, run_modalOpen]
  rw [product_eta]; constructor

theorem check_modalPiPull {g d f a c : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t (run .lock [d]) a))
    (h4 : Holds (.t (run .ann [d, a]) c))
    : Holds (.eq (run .modalPi [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a]), (run .pull [(run .ann [g, (run .pull [(run .lock [g]), (run .lock [d]), (run .under [g, d, f]), a])]), (run .ann [d, a]), (run .liftAnn [g, d, f, a]), c])]) (run .pull [g, d, f, (run .modalPi [d, a, c])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock] at h3
  cases h3; rename_i A
  simp only [run_ann] at h4
  cases h4; rename_i C
  simp only [run_modalPi, run_pull, run_lock, run_under, run_ann, run_liftAnn]
  rw [product_pull]; constructor

end World
end StrictFlat
end Context
end RSTT.Triangulated
