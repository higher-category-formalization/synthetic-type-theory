import FlatParameters.PairEntry

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def output (x a i u : Form) := lam (total x a) (overPair x a i u)
def curries (n : Nat) := baseAt n all fun x a i u =>
  all x fun j => all (app a j) fun v => app (output x a i u) (put x a j v)
def allCodes (n : Nat) := baseAt n all fun x a i u =>
  all (total x a) (app (output x a i u))
def allBody (n : Nat) := lam (curries n) fun h => lam (elimType n 0) fun k =>
  baseAt n lam fun x a i u =>
    four k x a (lam (total x a) (overPair x a i u)) (four h x a i u)
def allArgs (n : Nat) := arr (curries n) (arr (elimType n 0) (allCodes n))
theorem curried0 : Every .empty (curries 0 0) (.univ 1) := validate (by unfold accepts; decide +kernel)
theorem curried1 : Every .empty (curries 1 0) (.univ 2) := validate (by unfold accepts; decide +kernel)
theorem entryChange (n : Nat) : Conv (curries n 0) (entryType n 0) := by
  iterate 6 apply Conv.bind (.refl _)
  exact .beta
theorem allBodyTyped0 : Every .empty (allBody 0 0) (allArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem allBodyTyped1 : Every .empty (allBody 1 0) (allArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)


def collapses (n : Nat) := all (U n) fun x => all (arr x (U n)) fun a =>
  all (total x a) fun z =>
    arr (all x fun i => all (app a i) fun u => eq z (put x a i u)) (contr (total x a))
def collapseBody (n : Nat) := lam (elimType n n) fun k =>
  lam (U n) fun x => lam (arr x (U n)) fun a =>
    let d := total x a
    lam d fun z => lam (all x fun i => all (app a i) fun u => eq z (put x a i u)) fun p =>
      pair (contr d) z (four k x a (lam d (eq z)) p)
def collapseArgs (n : Nat) := arr (elimType n n) (collapses n)
theorem collapseBodyTyped0 : Every .empty (collapseBody 0 0) (collapseArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)



def allSteps (n : Nat) := evaluate (allBody n 0) (entry n) (Eliminate.term n 0).read
theorem allSteps0 : Every .empty (allSteps 0) (allCodes 0 0) :=
  (allBodyTyped0.app (entryTyped0.conv curried0 (entryChange 0).symm)).app small
theorem allSteps1 : Every .empty (allSteps 1) (allCodes 1 0) :=
  (allBodyTyped1.app (entryTyped1.conv curried1 (entryChange 1).symm)).app large
def collapse := Expr.two .app (collapseBody 0 0) (Eliminate.term 0 0).read
theorem collapseTyped : Every .empty collapse (collapses 0 0) :=
  collapseBodyTyped0.app small
end RSTT.FlatParameters.Derivation.PairPaths
