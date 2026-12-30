import ModalSTT.Evaluation
/-! Relative soundness for arbitrary derivations in a model of the signature. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry
open RSTT.ModalSTT

theorem Holds.equal {x y} (h : Holds.{u} (.eq x y)) : x = y := by cases h; rfl

theorem holds_section {G : World.{u}} {d : Display Fib.{u}} {a b : Hom G.obj d.V}
    {x : Sec d.p a} {y : Sec d.p b} (e : a = b) (f : x.map = y.map) :
    Holds (.eq (.m G ⟨d,a⟩ x) (.m G ⟨d,b⟩ y)) := by
  cases e
  have k : x = y := by cases x; cases y; congr
  cases k
  constructor

private theorem box_locked (G : World.{u}) (A : Fam G.lock) :
    run .box [.c G.lock, .t G.lock A] = .t G.lock (G.lock.boxTy A) :=
  run_box G.lock A

theorem lamAlong {Y X B E P V : Double.{u}} {a : Hom X B} {b : Hom Y B} (p : Hom E B)
    {q : Hom P V} (g : Hom Y X) (e : b = a.comp g) {c : Hom (Sec.context p a) V}
    (v : Sec q c) :
    (Split.lam (a := b) (v.pull (liftAlong p g e))).map = (Split.lam v).map.comp g := by
  subst b
  exact lam_natural v g

private theorem check_empty
    : Holds.{u} (.c (run .empty [])) := by
  simp only [run_empty]
  constructor

private theorem check_lock {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.c (run .lock [g])) := by
  cases h0; rename_i G
  simp only [run_lock]
  constructor

private theorem check_ext {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.c (run .ext [g, a])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext]
  constructor

private theorem check_ann {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.c (run .ann [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann]
  constructor

private theorem check_id {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.s g g (run .id [g])) := by
  cases h0; rename_i G
  simp only [run_id]
  constructor

private theorem check_terminal {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.s g (run .empty []) (run .terminal [g])) := by
  cases h0; rename_i G
  simp only [run_empty, run_terminal]
  constructor

private theorem check_compose {g d z f k : Value.{u}}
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

private theorem check_under {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.s (run .lock [g]) (run .lock [d]) (run .under [g, d, f])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_lock, run_under]
  constructor

private theorem check_key {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.s g (run .lock [g]) (run .key [g])) := by
  cases h0; rename_i G
  simp only [run_lock, run_key]
  constructor

private theorem check_drop {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.s (run .ext [g, a]) g (run .drop [g, a])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext, run_drop]
  constructor

private theorem check_forget {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.s (run .ann [g, a]) g (run .forget [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, run_forget]
  constructor

private theorem check_pull {g d f a : Value.{u}}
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

private theorem check_term {g d f a x : Value.{u}}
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

private theorem check_var {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.m (run .ext [g, a]) (run .pull [(run .ext [g, a]), g, (run .drop [g, a]), a]) (run .var [g, a])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext, run_pull, run_drop, run_var]
  constructor

private theorem check_fresh {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.m (run .lock [(run .ann [g, a])]) (run .pull [(run .lock [(run .ann [g, a])]), (run .lock [g]), (run .under [(run .ann [g, a]), g, (run .forget [g, a])]), a]) (run .fresh [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_lock, run_ann, run_pull, run_under, run_forget, run_fresh]
  constructor

private theorem check_pair {g d f a x : Value.{u}}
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

private theorem check_bind {g d f a x : Value.{u}}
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

private theorem check_leftId {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .compose [g, d, d, f, (run .id [d])]) f) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_compose, run_id]
  constructor

private theorem check_rightId {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .compose [g, g, d, (run .id [g]), f]) f) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_compose, run_id]
  constructor

private theorem check_assoc {g d f z k w u : Value.{u}}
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
  constructor

private theorem check_terminalUnique {g f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.s g (run .empty []) f))
    : Holds (.eq f (run .terminal [g])) := by
  cases h0; rename_i G
  simp only [run_empty] at h1
  cases h1; rename_i F
  simp only [run_terminal]
  rw [show F = terminalMap G.obj by apply Hom.ext; intros; rfl]; constructor

private theorem check_pullId {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.eq (run .pull [g, g, (run .id [g]), a]) a) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_pull, run_id]
  constructor

private theorem check_pullComp {g d f z k a : Value.{u}}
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
  constructor

private theorem check_termId {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.eq (run .term [g, g, (run .id [g]), a, x]) x) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_term, run_id]
  constructor

private theorem check_termComp {g d f z k a x : Value.{u}}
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
  constructor

private theorem check_lockTwice {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .lock [(run .lock [g])]) (run .lock [g])) := by
  cases h0; rename_i G
  simp only [run_lock]
  constructor

private theorem check_underId {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .under [g, g, (run .id [g])]) (run .id [(run .lock [g])])) := by
  cases h0; rename_i G
  simp only [run_under, run_id, run_lock]
  rw [freeze_id]; constructor

private theorem check_underComp {g d f z k : Value.{u}}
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
  rw [freeze_comp]; constructor

private theorem check_underTwice {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .under [(run .lock [g]), (run .lock [d]), (run .under [g, d, f])]) (run .under [g, d, f])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_under, run_lock]
  rw [freeze_twice]; constructor

private theorem check_keyNatural {g d f : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    : Holds (.eq (run .compose [g, (run .lock [g]), (run .lock [d]), (run .key [g]), (run .under [g, d, f])]) (run .compose [g, d, (run .lock [d]), f, (run .key [d])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  simp only [run_compose, run_lock, run_key, run_under]
  rw [unit_natural]; constructor

private theorem check_keyLocked {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .key [(run .lock [g])]) (run .id [(run .lock [g])])) := by
  cases h0; rename_i G
  simp only [run_key, run_lock, run_id]
  constructor

private theorem check_underKey {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.eq (run .under [g, (run .lock [g]), (run .key [g])]) (run .id [(run .lock [g])])) := by
  cases h0; rename_i G
  simp only [run_under, run_lock, run_key, run_id]
  rw [freeze_key]; constructor

private theorem check_dropPair {g d f a x : Value.{u}}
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
  constructor

private theorem check_varPair {g d f a x : Value.{u}}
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
  constructor

private theorem check_etaPair {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    : Holds (.eq (run .pair [(run .ext [g, a]), g, (run .drop [g, a]), a, (run .var [g, a])]) (run .id [(run .ext [g, a])])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_pair, run_ext, run_drop, run_var, run_id]
  constructor

private theorem check_forgetBind {g d f a x : Value.{u}}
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
  constructor

private theorem check_freshBind {g d f a x : Value.{u}}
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
  · exact congrArg A.name.comp ((freeze_comp (pop (G:=D) A) (World.bind F A X)).symm)
  · exact fresh_pair F A X

private theorem check_etaBind {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.eq (run .bind [(run .ann [g, a]), g, (run .forget [g, a]), a, (run .fresh [g, a])]) (run .id [(run .ann [g, a])])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_bind, run_ann, run_forget, run_fresh, run_id]
  rw [show World.bind (pop (G:=G) A) A (World.fresh G A) = Hom.id (G.scope A).obj from bind_fresh (G:=G.scope A) (D:=G) (A:=A) (Hom.id _)]; constructor

private theorem check_liftSub {g d f a : Value.{u}}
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

private theorem check_liftAnn {g d f a : Value.{u}}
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

private theorem check_box {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.t g (run .box [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_box]
  constructor

private theorem check_introBox {g a x : Value.{u}}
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

private theorem check_boxPull {g d f a : Value.{u}}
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
  rw [boxTy_pull]; constructor

private theorem check_introPull {g d f a x : Value.{u}}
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
  apply holds_section
  · exact name_pull F A.name
  · exact promote_pull F A X

private theorem check_includeAt {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.s (run .ann [g, a]) (run .ext [g, (run .box [g, a])]) (run .includeAt [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, run_ext, run_box, run_includeAt]
  constructor

private theorem check_recBox {g a c v : Value.{u}}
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

private theorem check_recBoxBeta {g a c v : Value.{u}}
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

private theorem check_includeLocked {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.s (run .ann [g, a]) (run .ann [g, (run .box [(run .lock [g]), a])]) (run .includeLocked [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_ann, box_locked, run_lock, run_includeLocked]
  constructor

private theorem check_recLocked {g a c v : Value.{u}}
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

private theorem check_recLockedBeta {g a c v : Value.{u}}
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

private theorem check_pi {g a c : Value.{u}}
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

private theorem check_lam {g a c v : Value.{u}}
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

private theorem check_app {g a c v : Value.{u}}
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

private theorem check_piBeta {g a c v : Value.{u}}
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
  rw [Split.piBeta]; constructor

private theorem check_piEta {g a c v : Value.{u}}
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
  rw [Split.piEta]; constructor

private theorem check_piPull {g d f a c : Value.{u}}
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
  unfold raise; rw [TypeOver.pi_pull]; constructor

private theorem check_modalPi {g a c : Value.{u}}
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

private theorem check_modalLam {g a c v : Value.{u}}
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

private theorem check_modalOpen {g a c v : Value.{u}}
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

private theorem check_modalPiBeta {g a c v : Value.{u}}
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
  rw [Split.piBeta]; constructor

private theorem check_modalPiEta {g a c v : Value.{u}}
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
  rw [Split.piEta]; constructor

private theorem check_modalPiPull {g d f a c : Value.{u}}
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
  rw [locked_pull]; constructor

private theorem check_one {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.t g (run .one [g])) := by
  cases h0; rename_i G
  simp only [run_one]
  constructor

private theorem check_star {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.m g (run .one [g]) (run .star [g])) := by
  cases h0; rename_i G
  simp only [run_one, run_star]
  constructor

private theorem check_sigma {g a c : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    : Holds (.t g (run .sigma [g, a, c])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_sigma]
  constructor

private theorem check_graph {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.s g (run .ext [g, a]) (run .graph [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_ext, run_graph]
  constructor

private theorem check_pack {g a c x y : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g a x))
    (h4 : Holds (.m g (run .pull [g, (run .ext [g, a]), (run .graph [g, a, x]), c]) y))
    : Holds (.m g (run .sigma [g, a, c]) (run .pack [g, a, c, x, y])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  cases h3; rename_i X
  simp only [run_pull, run_ext, run_graph] at h4
  cases h4; rename_i Y
  simp only [run_sigma, run_pack]
  constructor

private theorem check_fst {g a c z : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g (run .sigma [g, a, c]) z))
    : Holds (.m g a (run .fst [g, a, c, z])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_sigma] at h3
  cases h3; rename_i Z
  simp only [run_fst]
  constructor

private theorem check_snd {g a c z : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g (run .sigma [g, a, c]) z))
    : Holds (.m g (run .pull [g, (run .ext [g, a]), (run .graph [g, a, (run .fst [g, a, c, z])]), c]) (run .snd [g, a, c, z])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_sigma] at h3
  cases h3; rename_i Z
  simp only [run_pull, run_ext, run_graph, run_fst, run_snd]
  constructor

private theorem check_fstBeta {g a c x y : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g a x))
    (h4 : Holds (.m g (run .pull [g, (run .ext [g, a]), (run .graph [g, a, x]), c]) y))
    : Holds (.eq (run .fst [g, a, c, (run .pack [g, a, c, x, y])]) x) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  cases h3; rename_i X
  simp only [run_pull, run_ext, run_graph] at h4
  cases h4; rename_i Y
  simp only [run_fst, run_pack]
  rw [first_tuple]; constructor

private theorem check_sndBeta {g a c x y : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g a x))
    (h4 : Holds (.m g (run .pull [g, (run .ext [g, a]), (run .graph [g, a, x]), c]) y))
    : Holds (.eq (run .snd [g, a, c, (run .pack [g, a, c, x, y])]) y) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  cases h3; rename_i X
  simp only [run_pull, run_ext, run_graph] at h4
  cases h4; rename_i Y
  simp only [run_snd, run_pack]
  apply holds_section
  · rw [first_tuple]
  · exact congrArg Sec.map (second_tuple X Y)

private theorem check_sigmaEta {g a c z : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.t (run .ext [g, a]) c))
    (h3 : Holds (.m g (run .sigma [g, a, c]) z))
    : Holds (.eq (run .pack [g, a, c, (run .fst [g, a, c, z]), (run .snd [g, a, c, z])]) z) := by
  cases h0; rename_i G
  cases h1; rename_i A
  simp only [run_ext] at h2
  cases h2; rename_i C
  simp only [run_sigma] at h3
  cases h3; rename_i Z
  simp only [run_pack, run_fst, run_snd]
  rw [sumEta]; constructor

private theorem check_sigmaPull {g d f a c : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.t (run .ext [d, a]) c))
    : Holds (.eq (run .sigma [g, (run .pull [g, d, f, a]), (run .pull [(run .ext [g, (run .pull [g, d, f, a])]), (run .ext [d, a]), (run .liftSub [g, d, f, a]), c])]) (run .pull [g, d, f, (run .sigma [d, a, c])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  simp only [run_ext] at h4
  cases h4; rename_i C
  simp only [run_sigma, run_pull, run_ext, run_liftSub]
  unfold raise; rw [TypeOver.sigma_pull]; constructor

private theorem check_path {g a x y : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    (h3 : Holds (.m g a y))
    : Holds (.t g (run .path [g, a, x, y])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  cases h3; rename_i Y
  simp only [run_path]
  constructor

private theorem check_reflAt {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.m g (run .path [g, a, x, x]) (run .reflAt [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_path, run_reflAt]
  constructor

private theorem check_based {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.c (run .based [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_based]
  constructor

private theorem check_center {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.s g (run .based [g, a, x]) (run .center [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_based, run_center]
  constructor

private theorem check_endPath {g a x y p : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    (h3 : Holds (.m g a y))
    (h4 : Holds (.m g (run .path [g, a, x, y]) p))
    : Holds (.s g (run .based [g, a, x]) (run .endPath [g, a, x, y, p])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  cases h3; rename_i Y
  simp only [run_path] at h4
  cases h4; rename_i P
  simp only [run_based, run_endPath]
  constructor

private theorem check_centerRefl {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.eq (run .endPath [g, a, x, x, (run .reflAt [g, a, x])]) (run .center [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_endPath, run_reflAt, run_center]
  constructor

private theorem check_indPath {g a x c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    (h3 : Holds (.t (run .based [g, a, x]) c))
    (h4 : Holds (.m g (run .pull [g, (run .based [g, a, x]), (run .center [g, a, x]), c]) v))
    : Holds (.m (run .based [g, a, x]) c (run .indPath [g, a, x, c, v])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_based] at h3
  cases h3; rename_i C
  simp only [run_pull, run_based, run_center] at h4
  cases h4; rename_i V
  simp only [run_based, run_indPath]
  constructor

private theorem check_indBeta {g a x c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    (h3 : Holds (.t (run .based [g, a, x]) c))
    (h4 : Holds (.m g (run .pull [g, (run .based [g, a, x]), (run .center [g, a, x]), c]) v))
    : Holds (.eq (run .term [g, (run .based [g, a, x]), (run .center [g, a, x]), c, (run .indPath [g, a, x, c, v])]) v) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_based] at h3
  cases h3; rename_i C
  simp only [run_pull, run_based, run_center] at h4
  cases h4; rename_i V
  simp only [run_term, run_based, run_center, run_indPath]
  rw [pathInd_beta]; constructor

private theorem check_pathPull {g d f a x y : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.m d a x))
    (h5 : Holds (.m d a y))
    : Holds (.eq (run .path [g, (run .pull [g, d, f, a]), (run .term [g, d, f, a, x]), (run .term [g, d, f, a, y])]) (run .pull [g, d, f, (run .path [d, a, x, y])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  cases h4; rename_i X
  cases h5; rename_i Y
  simp only [run_path, run_pull, run_term]
  constructor

private theorem check_shiftPath {g d f a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.m d a x))
    : Holds (.s (run .based [g, (run .pull [g, d, f, a]), (run .term [g, d, f, a, x])]) (run .based [d, a, x]) (run .shiftPath [g, d, f, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  cases h4; rename_i X
  simp only [run_based, run_pull, run_term, run_shiftPath]
  constructor

private theorem check_jPull {g d f a x c v : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.c d))
    (h2 : Holds (.s g d f))
    (h3 : Holds (.t d a))
    (h4 : Holds (.m d a x))
    (h5 : Holds (.t (run .based [d, a, x]) c))
    (h6 : Holds (.m d (run .pull [d, (run .based [d, a, x]), (run .center [d, a, x]), c]) v))
    : Holds (.eq (run .indPath [g, (run .pull [g, d, f, a]), (run .term [g, d, f, a, x]), (run .pull [(run .based [g, (run .pull [g, d, f, a]), (run .term [g, d, f, a, x])]), (run .based [d, a, x]), (run .shiftPath [g, d, f, a, x]), c]), (run .term [g, d, f, (run .pull [d, (run .based [d, a, x]), (run .center [d, a, x]), c]), v])]) (run .term [(run .based [g, (run .pull [g, d, f, a]), (run .term [g, d, f, a, x])]), (run .based [d, a, x]), (run .shiftPath [g, d, f, a, x]), c, (run .indPath [d, a, x, c, v])])) := by
  cases h0; rename_i G
  cases h1; rename_i D
  cases h2; rename_i F
  cases h3; rename_i A
  cases h4; rename_i X
  simp only [run_based] at h5
  cases h5; rename_i C
  simp only [run_pull, run_based, run_center] at h6
  cases h6; rename_i V
  simp only [run_indPath, run_pull, run_term, run_based, run_shiftPath, run_center]
  erw [run_indPath G (A.pull F) (X.pull F) (C.pull (D.shiftPath A X F)) (V.pull F),pathInd_natural]; constructor

private theorem check_dropInclude {g a : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t (run .lock [g]) a))
    : Holds (.eq (run .compose [(run .ann [g, a]), (run .ext [g, (run .box [g, a])]), g, (run .includeAt [g, a]), (run .drop [g, (run .box [g, a])])]) (run .forget [g, a])) := by
  cases h0; rename_i G
  simp only [run_lock] at h1
  cases h1; rename_i A
  simp only [run_compose, run_ann, run_ext, run_box, run_includeAt, run_drop, run_forget]
  constructor

private theorem check_pairComp {g d f z k a x : Value.{u}}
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
  erw [run_pair G Z (K.comp F) A (X.pull F)]; constructor

private theorem check_graphPair {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.eq (run .graph [g, a, x]) (run .pair [g, g, (run .id [g]), a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_graph, run_id]
  erw [run_pair G G (Hom.id G.obj) A X]; constructor

private theorem check_raiseDrop {g d f a : Value.{u}}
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
  constructor

private theorem check_raiseForget {g d f a : Value.{u}}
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
  constructor

private theorem check_lamPull {g d f a c v : Value.{u}}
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
  · exact Split.name_pull C.name F
  · exact lam_natural V F

private theorem check_modalLamPull {g d f a c v : Value.{u}}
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
  · exact pullAlong _ F (name_pull F A.name) C.name
  · exact lamAlong _ F (name_pull F A.name) V

private theorem check_boxAt {g a x : Value.{u}}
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
  let v : Val (A.pull (freeze (G:=G) (D:=G) (Hom.id G.obj))) :=
    ⟨X.map,by rw [freeze_id]; exact X.lies⟩
  have k : Value.m G.lock A X = Value.m G.lock (A.pull (freeze (G:=G) (D:=G) (Hom.id G.obj))) v :=
    (holds_section (G:=G.lock) (d:=A.d) (a:=A.name) (b:=(A.pull (freeze (G:=G) (D:=G) (Hom.id G.obj))).name)
      (x:=X) (y:=v) (congrArg A.name.comp (freeze_id G).symm) rfl).equal
  rw [k, run_bind, run_compose]
  constructor

def Models (th : ModalTheory) (ρ : Nat → Value.{u}) :=
  ∀ j, th j → Holds (j.map (eval ρ))

theorem sound {th : ModalTheory} {ρ : Nat → Value.{u}} (h : Models th ρ)
    {j} (d : Derives th j) : Holds (j.map (eval ρ)) := by
  induction d with
| hyp v => exact h _ v
| refl x => exact Holds.eq _
| symm _ i => simp only [Fact.map] at *; rw [i.equal]; constructor
| trans _ _ i k => simp only [Fact.map] at *; rw [i.equal,k.equal]; constructor
| congr o l r _ i =>
    simp only [Fact.map,eval,Raw.fold_call,List.map_append,List.map_cons] at *
    rw [i.equal]; constructor
| convC _ _ i j => simp only [Fact.map] at *; rwa [← j.equal]
| convS _ _ _ _ i j k l => simp only [Fact.map] at *; rwa [← j.equal,← k.equal,← l.equal]
| convT _ _ _ i j k => simp only [Fact.map] at *; rwa [← j.equal,← k.equal]
| convM _ _ _ _ i j k l => simp only [Fact.map] at *; rwa [← j.equal,← k.equal,← l.equal]
| empty => exact check_empty
| lock _ i0 => exact check_lock i0
| ext _ _ i0 i1 => exact check_ext i0 i1
| ann _ _ i0 i1 => exact check_ann i0 i1
| id _ i0 => exact check_id i0
| terminal _ i0 => exact check_terminal i0
| compose _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_compose i0 i1 i2 i3 i4
| under _ _ _ i0 i1 i2 => exact check_under i0 i1 i2
| key _ i0 => exact check_key i0
| drop _ _ i0 i1 => exact check_drop i0 i1
| forget _ _ i0 i1 => exact check_forget i0 i1
| pull _ _ _ _ i0 i1 i2 i3 => exact check_pull i0 i1 i2 i3
| term _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_term i0 i1 i2 i3 i4
| var _ _ i0 i1 => exact check_var i0 i1
| fresh _ _ i0 i1 => exact check_fresh i0 i1
| pair _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_pair i0 i1 i2 i3 i4
| bind _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_bind i0 i1 i2 i3 i4
| leftId _ _ _ i0 i1 i2 => exact check_leftId i0 i1 i2
| rightId _ _ _ i0 i1 i2 => exact check_rightId i0 i1 i2
| assoc _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_assoc i0 i1 i2 i3 i4 i5 i6
| terminalUnique _ _ i0 i1 => exact check_terminalUnique i0 i1
| pullId _ _ i0 i1 => exact check_pullId i0 i1
| pullComp _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_pullComp i0 i1 i2 i3 i4 i5
| termId _ _ _ i0 i1 i2 => exact check_termId i0 i1 i2
| termComp _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_termComp i0 i1 i2 i3 i4 i5 i6
| lockTwice _ i0 => exact check_lockTwice i0
| underId _ i0 => exact check_underId i0
| underComp _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_underComp i0 i1 i2 i3 i4
| underTwice _ _ _ i0 i1 i2 => exact check_underTwice i0 i1 i2
| keyNatural _ _ _ i0 i1 i2 => exact check_keyNatural i0 i1 i2
| keyLocked _ i0 => exact check_keyLocked i0
| underKey _ i0 => exact check_underKey i0
| dropPair _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_dropPair i0 i1 i2 i3 i4
| varPair _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_varPair i0 i1 i2 i3 i4
| etaPair _ _ i0 i1 => exact check_etaPair i0 i1
| forgetBind _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_forgetBind i0 i1 i2 i3 i4
| freshBind _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_freshBind i0 i1 i2 i3 i4
| etaBind _ _ i0 i1 => exact check_etaBind i0 i1
| liftSub _ _ _ _ i0 i1 i2 i3 => exact check_liftSub i0 i1 i2 i3
| liftAnn _ _ _ _ i0 i1 i2 i3 => exact check_liftAnn i0 i1 i2 i3
| box _ _ i0 i1 => exact check_box i0 i1
| introBox _ _ _ i0 i1 i2 => exact check_introBox i0 i1 i2
| boxPull _ _ _ _ i0 i1 i2 i3 => exact check_boxPull i0 i1 i2 i3
| introPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_introPull i0 i1 i2 i3 i4
| includeAt _ _ i0 i1 => exact check_includeAt i0 i1
| recBox _ _ _ _ i0 i1 i2 i3 => exact check_recBox i0 i1 i2 i3
| recBoxBeta _ _ _ _ i0 i1 i2 i3 => exact check_recBoxBeta i0 i1 i2 i3
| includeLocked _ _ i0 i1 => exact check_includeLocked i0 i1
| recLocked _ _ _ _ i0 i1 i2 i3 => exact check_recLocked i0 i1 i2 i3
| recLockedBeta _ _ _ _ i0 i1 i2 i3 => exact check_recLockedBeta i0 i1 i2 i3
| pi _ _ _ i0 i1 i2 => exact check_pi i0 i1 i2
| lam _ _ _ _ i0 i1 i2 i3 => exact check_lam i0 i1 i2 i3
| app _ _ _ _ i0 i1 i2 i3 => exact check_app i0 i1 i2 i3
| piBeta _ _ _ _ i0 i1 i2 i3 => exact check_piBeta i0 i1 i2 i3
| piEta _ _ _ _ i0 i1 i2 i3 => exact check_piEta i0 i1 i2 i3
| piPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_piPull i0 i1 i2 i3 i4
| modalPi _ _ _ i0 i1 i2 => exact check_modalPi i0 i1 i2
| modalLam _ _ _ _ i0 i1 i2 i3 => exact check_modalLam i0 i1 i2 i3
| modalOpen _ _ _ _ i0 i1 i2 i3 => exact check_modalOpen i0 i1 i2 i3
| modalPiBeta _ _ _ _ i0 i1 i2 i3 => exact check_modalPiBeta i0 i1 i2 i3
| modalPiEta _ _ _ _ i0 i1 i2 i3 => exact check_modalPiEta i0 i1 i2 i3
| modalPiPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_modalPiPull i0 i1 i2 i3 i4
| one _ i0 => exact check_one i0
| star _ i0 => exact check_star i0
| sigma _ _ _ i0 i1 i2 => exact check_sigma i0 i1 i2
| graph _ _ _ i0 i1 i2 => exact check_graph i0 i1 i2
| pack _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_pack i0 i1 i2 i3 i4
| fst _ _ _ _ i0 i1 i2 i3 => exact check_fst i0 i1 i2 i3
| snd _ _ _ _ i0 i1 i2 i3 => exact check_snd i0 i1 i2 i3
| fstBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_fstBeta i0 i1 i2 i3 i4
| sndBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_sndBeta i0 i1 i2 i3 i4
| sigmaEta _ _ _ _ i0 i1 i2 i3 => exact check_sigmaEta i0 i1 i2 i3
| sigmaPull _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_sigmaPull i0 i1 i2 i3 i4
| path _ _ _ _ i0 i1 i2 i3 => exact check_path i0 i1 i2 i3
| reflAt _ _ _ i0 i1 i2 => exact check_reflAt i0 i1 i2
| based _ _ _ i0 i1 i2 => exact check_based i0 i1 i2
| center _ _ _ i0 i1 i2 => exact check_center i0 i1 i2
| endPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_endPath i0 i1 i2 i3 i4
| centerRefl _ _ _ i0 i1 i2 => exact check_centerRefl i0 i1 i2
| indPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_indPath i0 i1 i2 i3 i4
| indBeta _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_indBeta i0 i1 i2 i3 i4
| pathPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_pathPull i0 i1 i2 i3 i4 i5
| shiftPath _ _ _ _ _ i0 i1 i2 i3 i4 => exact check_shiftPath i0 i1 i2 i3 i4
| jPull _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_jPull i0 i1 i2 i3 i4 i5 i6
| dropInclude _ _ i0 i1 => exact check_dropInclude i0 i1
| pairComp _ _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 i6 => exact check_pairComp i0 i1 i2 i3 i4 i5 i6
| graphPair _ _ _ i0 i1 i2 => exact check_graphPair i0 i1 i2
| raiseDrop _ _ _ _ i0 i1 i2 i3 => exact check_raiseDrop i0 i1 i2 i3
| raiseForget _ _ _ _ i0 i1 i2 i3 => exact check_raiseForget i0 i1 i2 i3
| lamPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_lamPull i0 i1 i2 i3 i4 i5
| modalLamPull _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 => exact check_modalLamPull i0 i1 i2 i3 i4 i5
| boxAt _ _ _ i0 i1 i2 => exact check_boxAt i0 i1 i2

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
