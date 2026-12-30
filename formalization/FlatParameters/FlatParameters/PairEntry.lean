import FlatParameters.PairCenter
import FlatParameters.PairElim

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def atCode (x a i u z r : Form) :=
  eq (center x a i u) (pair (bundle x a i u) z r)
def overPair (x a i u z : Form) :=
  all (app (motive x a i u) z) (atCode x a i u z)
def atEntry (x a i u : Form) :=
  all x fun j => all (app a j) fun v => overPair x a i u (put x a j v)
def entryType (n : Nat) := baseAt n all atEntry
def entryBody (n : Nat) := lam (pointType n) fun h => lam (elimType n 0) fun k =>
  baseAt n lam fun x a i u => lam x fun j => lam (app a j) fun v =>
    let t := eq i j
    let d := lam t fun p => eq (carry 0 x a i u j p) v
    let m := lam (code x a i j u v) (atCode x a i u (put x a j v))
    let f := lam t fun p => app (six h x a i u j p) v
    four k t d m f
def entryArgs (n : Nat) := arr (pointType n) (arr (elimType n 0) (entryType n))
theorem entryBodyTyped0 : Every .empty (entryBody 0 0) (entryArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem entryBodyTyped1 : Every .empty (entryBody 1 0) (entryArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)



def entry (n : Nat) := Expr.two .app (.two .app (entryBody n 0) (point n 0)) (Eliminate.term n 0).read
theorem entryTyped0 : Every .empty (entry 0) (entryType 0 0) :=
  (entryBodyTyped0.app pointTyped0).app small
theorem entryTyped1 : Every .empty (entry 1) (entryType 1 0) :=
  (entryBodyTyped1.app pointTyped1).app large
end RSTT.FlatParameters.Derivation.PairPaths
