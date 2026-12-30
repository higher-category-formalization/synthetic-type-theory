import FlatParameters.Glue36

/-! Remember the source element over the lower endpoint by based path induction. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open MarkedRows.Variables (valid checkOpen)

def compatible (b a f g : Form) := all (app a b) fun z => eq (app f z) (two g b z)
def range (i b e a f : Form) :=
  all i fun j => arr (app a j) (glued (app a b) (app a e) f (eq j b))

namespace Origin
def i := free 0
def b := free 1
def e := free 2
def a := free 3
def f := free 4
def g := free 5
def h := free 6
def frame :=
  ([compatible b a f g 6,shiftType i e a 5,arr (app a b) (app a e) 4,
    arr i (U 0) 3,i 2,i 1,U 0 0] : List Expr).foldr (fun y u => Scope.bind u y) Scope.empty
theorem ready : Every frame.env (insert i b e a f g h 7) (range i b e a f 7) :=
  checkOpen (σ:=frame) (by unfold valid; decide +kernel)

end Origin

def moveAt (k : Form → Form → Form) :=
  all (arr I (U 0)) fun a => all (moves I lo hi a) (k a)
def forwardRule := moveAt fun a _ => shiftType I hi a
def lowRule := moveAt fun a v => compatible lo a (app v (idLine I)) (advance a v)
def highRule := moveAt fun a v => compatible hi a (app v (highLine I hi)) (advance a v)

theorem forwardTyped (Γ : Env) : Judges Γ (supply (path 0)) (forwardRule 0) := by
  have k : Judges Γ (path 0) (pathRule 0) := pathChecked.closed 0 Γ
  have p := (((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .join)
  exact (((p.app (.basic .joinComm)).app (Relative.Lattice.joinBTyped Γ)).app
    (Relative.Lattice.joinHTyped Γ)).app (.basic .intervalSet)
theorem lowTyped (Γ : Env) : Judges Γ (supply lowerOp) (lowRule 0) := by
  have k : Judges Γ lowerOp (lowerRule 0) := lowerReady.closed 0 Γ
  have p := (((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .join)
  exact (((p.app (.basic .joinComm)).app (Relative.Lattice.joinBTyped Γ)).app
    (Relative.Lattice.joinHTyped Γ)).app (.basic .intervalSet)
theorem highTyped (Γ : Env) : Judges Γ (supply upperOp) (highRule 0) := by
  have k : Judges Γ upperOp (upperRule 0) := upperReady.closed 0 Γ
  have p := (((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .join)
  exact (((p.app (.basic .joinComm)).app (Relative.Lattice.joinBTyped Γ)).app
    (Relative.Lattice.joinHTyped Γ)).app (.basic .intervalSet)

end RSTT.FlatParameters.Derivation.Glue36
