import FlatParameters.EdgeRule

/-! Apply the sorting test to a triangle in the total space. This restores a family and its section at the same time. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Total
def test (t : Form) := all (arrow t) fun d => arr (rows t d) (U 0)
def cut (t f g q : Form) := lam t fun z => two q (app f z) (app g z)
def coords (i t : Form) := arr t i
def unsorted (n : Nat) (i t f g : Form) :=
  all (U n) fun x => all (arr (arr t x) (U 0)) fun p =>
    arr (all (arr i (arr i x)) fun q => app p (cut t f g q)) (all (arr t x) (app p))
def faces (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (U 0) fun t => k (coords i t) fun f => k (coords i t) (body i t f)
def bodyAt (i a q : Form) := lam i fun u => lam i fun v => app a (two q u v)
def over (i a q : Form) := all i fun u => all i (app (app (bodyAt i a q) u))
def overSquares (i t f g m x a : Form) := all (arr i (arr i x)) fun q =>
  all (over i a q) fun b => two m (cut t f g (bodyAt i a q)) (cut t f g b)
def overTriangles (t m x a : Form) := all (arr t x) fun q =>
  let d := lam t fun z => app a (app q z)
  all (rows t d) fun b => two m d (lam t (app b))
def restore (n : Nat) := faces lam fun i t f g => lam (unsorted n i t f g) fun un =>
  lam (test t) fun m => lam (U n) fun x => lam (arrow x) fun a =>
  lam (overSquares i t f g m x a) fun check =>
    let s := Form.sum x (app a)
    let p := lam (arr t s) fun r => two m (lam t fun z => app a (fst (app r z)))
      (lam t fun z => snd (app r z))
    let h := lam (arr i (arr i s)) fun r =>
      two check (lam i fun u => lam i fun v => fst (two r u v))
        (lam i fun u => lam i fun v => snd (two r u v))
    lam (arr t x) fun q => lam (rows t (lam t fun z => app a (app q z))) fun b =>
      four un s p h (lam t fun z => pair s (app q z) (app b z))
def restoreType (n : Nat) (i t f g : Form) := arr (unsorted n i t f g) (
  all (test t) fun m => all (U n) fun x => all (arrow x) fun a =>
    arr (overSquares i t f g m x a) (overTriangles t m x a))
def restoring (n : Nat) := faces all (restoreType n)
theorem restore0 : Every .empty (restore 0 0) (restoring 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem restore1 : Every .empty (restore 1 0) (restoring 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Total

end RSTT.FlatParameters.Derivation.EdgeComposition
