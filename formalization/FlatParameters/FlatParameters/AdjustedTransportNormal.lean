import FlatParameters.AdjustedTransportConfigure
import FlatParameters.Triangle39Height

/-! Coordinates for a single fiber label over the triangle, in the context X, A, w, u, t. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product)
open Triangle39 (branch topWitness)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def X := free 0
def A := free 1
def W := free 2
def Z := free 3
def T := free 4
def line (l : Form) := lam I fun j => pair (product X TT.simplex) Z (app l j)
def family := lam TT.simplex fun y => app A (pair (product X TT.simplex) Z y)
def action := lam (arr I TT.simplex) fun l => lam (app family (app l lo)) fun z =>
  app (fst (two W (line l) z)) hi
def r := Open.r
def seg := Glue36.segment I (constant .join) T
def low := Glue36.startAt I lo (constant .join) (constant .joinComm)
  (fun _ => Relative.Lattice.joinB) T
def high := Glue36.endAt I hi (constant .join) (constant .joinComm)
  (fun _ => Relative.Lattice.joinH) T
def top : Form := fun n => topWitness (T n)
def source := app family (two r T lo)
def target := all source fun z =>
  eq (Motion.value TT.simplex family action hi (app r T) (app r hi) top z)
    (two action (app r hi) (Path.run I lo hi family action r seg T low hi high z))

end RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
