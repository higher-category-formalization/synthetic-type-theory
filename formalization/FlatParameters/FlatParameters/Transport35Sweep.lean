import FlatParameters.Transport35Faces

/-! Every base line determines a square by varying the interval
coordinate. Apply the two triangle criteria and evaluate the chosen
vertical lifts at the upper endpoint. -/

namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

namespace Sweep

def height (i x a j : Form) := lam x fun u => app a (pair (product x i) u j)
def line (i x a u : Form) := lam i fun j => app a (pair (product x i) u j)
def supply (i b m x a : Form) :=
  all x fun u => GlueLift.select i b (line i x a u) (app m (line i x a u))
def send (i b e x a h : Form) := lam x fun u =>
  lam (app (line i x a u) b) fun t => app (fst (two h u t)) e
def outcome (i b e m x a h : Form) :=
  GlueLift.markMap i m x (height i x a b) (height i x a e) (send i b e x a h)

def data (n : Nat) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (GlueLift.mapType i) fun m =>
  k (U n) fun x => k (arrow (product x i)) fun a =>
  k (Faces.needs i b e m x a) fun z =>
  k (supply i b m x a) (body i b e m x a z)

def rule (n : Nat) := data n all fun i b e m x a _ h => outcome i b e m x a h
def proof (n : Nat) := lam Square.rule fun s =>
  data n lam fun i b e m x a z h =>
    lam (arr i x) fun u =>
      let d := Faces.diagram i x a u
      let l := lam i fun j => app h (app u j)
      app (six s i b e m d (app z u)) l
def inputs (n : Nat) := arr Square.rule (rule n)

theorem checked0 : Every .empty (proof 0 0) (inputs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (proof 1 0) (inputs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def op (n : Nat) := Expr.two .app (proof n 0) Square.op
theorem ready0 : Every .empty (op 0) (rule 0 0) :=
  checked0.app Square.ready
theorem ready1 : Every .empty (op 1) (rule 1 0) :=
  checked1.app Square.ready

end Sweep
end RSTT.FlatParameters.Derivation.Transport35
