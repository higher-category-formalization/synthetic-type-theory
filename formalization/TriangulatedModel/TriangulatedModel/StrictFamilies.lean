import TriangulatedModel.StrictStructural

/-! # Cubical interpretation of explicit substitutions from one through jPull -/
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

theorem check_one {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.t g (run .one [g])) := by
  cases h0; rename_i G
  simp only [run_one]
  constructor

theorem check_star {g : Value.{u}}
    (h0 : Holds (.c g))
    : Holds (.m g (run .one [g]) (run .star [g])) := by
  cases h0; rename_i G
  simp only [run_one, run_star]
  constructor

theorem check_sigma {g a c : Value.{u}}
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

theorem check_graph {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.s g (run .ext [g, a]) (run .graph [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_ext, run_graph]
  constructor

theorem check_pack {g a c x y : Value.{u}}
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

theorem check_fst {g a c z : Value.{u}}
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

theorem check_snd {g a c z : Value.{u}}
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

theorem check_fstBeta {g a c x y : Value.{u}}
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
  rw [Family.first_beta]; constructor

theorem check_sndBeta {g a c x y : Value.{u}}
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
  · rw [Family.first_beta]
  · exact heq_of_eq (A.second_beta C X Y)

theorem check_sigmaEta {g a c z : Value.{u}}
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
  rw [Family.sum_eta]; constructor

theorem check_sigmaPull {g d f a c : Value.{u}}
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
  rw [Family.sigma_pull]; constructor

theorem check_path {g a x y : Value.{u}}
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

theorem check_reflAt {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.m g (run .path [g, a, x, x]) (run .reflAt [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_path, run_reflAt]
  constructor

theorem check_based {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.c (run .based [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_based]
  constructor

theorem check_center {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.s g (run .based [g, a, x]) (run .center [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_based, run_center]
  constructor

theorem check_endPath {g a x y p : Value.{u}}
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

theorem check_centerRefl {g a x : Value.{u}}
    (h0 : Holds (.c g))
    (h1 : Holds (.t g a))
    (h2 : Holds (.m g a x))
    : Holds (.eq (run .endPath [g, a, x, x, (run .reflAt [g, a, x])]) (run .center [g, a, x])) := by
  cases h0; rename_i G
  cases h1; rename_i A
  cases h2; rename_i X
  simp only [run_endPath, run_reflAt, run_center]
  constructor

theorem check_indPath {g a x c v : Value.{u}}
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

theorem check_indBeta {g a x c v : Value.{u}}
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
  rw [Family.basedJ_beta]; constructor

theorem check_pathPull {g d f a x y : Value.{u}}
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
  rw [Family.identity_pull]; constructor

theorem check_shiftPath {g d f a x : Value.{u}}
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

theorem check_jPull {g d f a x c v : Value.{u}}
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
  have k : Value.m G ((C.pull (A.atRefl X)).pull F) (substitute V F) =
      Value.m G _ (A.basedCase X C V F) := by
    apply Holds.equal
    apply holds_section
    · rw [pull_comp,pull_comp,A.basedLift_refl]
    · rfl
  rw [k,run_indPath,Family.basedJ_pull]; constructor

end World
end StrictFlat
end Context
end RSTT.Triangulated
