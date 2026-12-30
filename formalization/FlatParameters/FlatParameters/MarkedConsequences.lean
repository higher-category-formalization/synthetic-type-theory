import FlatParameters.MarkedSupply

/-! Read a lift and prove that the forgetful projection takes every
local edge to a local edge, using uniqueness only for the latter. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow glueAt)
open GlueLift (zeros mapType identify)
set_option maxRecDepth 38000
set_option maxHeartbeats 9500000

def wrap (i b m l : Form) := all (arrow i) fun a =>
  arr (GlueLift.select i b a (app m a)) (app l a)
def chooseType := baseVariables all fun i b m s => all (GlueLift.pred i) fun l =>
  arr (wrap i b m l) (arr (supplied i b m s) (lineLift i b m s l))
def chooseBody := lam chosenRule fun get => baseVariables lam fun i b m s =>
  lam (GlueLift.pred i) fun l => lam (wrap i b m l) fun make => lam (supplied i b m s) fun cert =>
    lineData i b m s lam fun f g h k sf sg e =>
      let q := zeros i b k
      let a := glueAt i f g h q
      let z := app (six cert f g h k sf sg) e
      two make a (six get i b a (app m a) (reports i m f g h q) z)
def preserveType := baseVariables all fun i b m s => all (GlueLift.pred i) fun l =>
  arr (identify i b m l) (arr (supplied i b m s) (linePreserves i b m s l))
def preserveBody := lam arbitraryRule fun get => baseVariables lam fun i b m s =>
  lam (GlueLift.pred i) fun l => lam (identify i b m l) fun make => lam (supplied i b m s) fun cert =>
    lineData i b m s lam fun f g h k sf sg e =>
      let q := zeros i b k
      let a := glueAt i f g h q
      let z := app (six cert f g h k sf sg) e
      lam (app l a) fun un =>
        app (six get i b a (app m a) (reports i m f g h q) z) (two make a un)

theorem chooseChecked : Every .empty (chooseBody 0) (arr chosenRule chooseType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem preserveChecked : Every .empty (preserveBody 0) (arr arbitraryRule preserveType 0) :=
  validate (by unfold accepts; decide +kernel)

def chooseOp := Expr.two .app (chooseBody 0) (chosenBody 0)
def preserveOp := Expr.two .app (preserveBody 0) (arbitraryBody 0)
theorem chooseReady : Every .empty chooseOp (chooseType 0) := chooseChecked.app chosenChecked
theorem preserveReady : Every .empty preserveOp (preserveType 0) := preserveChecked.app arbitraryChecked

end RSTT.FlatParameters.Derivation.MarkedRows
