import FlatParameters.TrianglePath

/-! Any test on triangle diagrams of a family may be checked on
squares if the triangle is a retract. Extensionality is used only for
the endomaps of the small triangle. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Sorting
open Script

def onTriangle (t h f : Script) := lam t fun z => app h (app f z)
def onSquare (t h l r f : Script) :=
  lam t fun z => app h (bin f (app l z) (app r z))

def test (n : Nat) (i t l r : Script) :=
  piT (U (n+1)) fun x => piT (arr x (U n)) fun h =>
  piT (arr (arr t (U n)) (U n)) fun p =>
    arr (piT (arr i (arr i x)) fun u => app p (onSquare t h l r u))
      (piT (arr t x) fun f => app p (onTriangle t h f))

def rev (t l r s : Script) := lam t fun z => bin s (app l z) (app r z)
def fixed (t l r s : Script) :=
  piT t fun z => path z (bin s (app l z) (app r z))

def transferType (n : Nat) :=
  piT (U n) fun i => piT (U n) fun t => piT (arr t i) fun l => piT (arr t i) fun r =>
  piT (arr i (arr i t)) fun s => arr (fixed t l r s) (test n i t l r)

def transfer (n : Nat) := lam (extType n) fun ext =>
  lam (U n) fun i => lam (U n) fun t => lam (arr t i) fun l => lam (arr t i) fun r =>
  lam (arr i (arr i t)) fun s => lam (fixed t l r s) fun e =>
  lam (U (n+1)) fun x => lam (arr x (U n)) fun h =>
  lam (arr (arr t (U n)) (U n)) fun p =>
  lam (piT (arr i (arr i x)) fun u => app p (onSquare t h l r u)) fun k =>
  lam (arr t x) fun f =>
    let d := rev t l r s
    let b := arr t t
    let w := app (bin (bin ext t (lam t fun _ => t)) (idF t) d) e
    let q := reversePath n b (idF t) d w
    let u := lam i fun v => lam i fun z => app f (bin s v z)
    let motive := lam b fun g => app p (lam t fun z => app h (app f (app g z)))
    transport n b motive d (app k u) (idF t) q

def inputs (n : Nat) := arr (extType n) (transferType n)
theorem transferTyped :
    Every .empty (transfer 0).read (inputs 0).read :=
  verified (t := transfer 0) (a := inputs 0) 80 (by unfold derivable; decide +kernel)
end Sorting

end RSTT.FlatParameters.Derivation
