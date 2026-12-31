import FlatParameters.AdjustedTransportPath
import FlatParameters.Triangle39Set
import FlatParameters.Triangle39Wedge

/-! Specialize the square reparametrization to the interval and the triangular set. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Transport35.Square (horizontal diag)

namespace Open
open Triangle39 (coordinates joinPair joinPairTyped shapeSet)
open Triangle (shape shapeTyped)
def A := free 0
def W := free 1
def T := free 2
def M := Motion.lifts I lo hi TT.simplex
def L := arrow TT.simplex 0
def V := M A 1
def stage (Γ : Env) := ((Γ.bind L).bind V).bind (I 0)
def r : Form := lam I fun i => lam I fun j => two (fun _ => joinPair) i j
def seg := Glue36.segment I (constant .join) T
def beginAt := Glue36.startAt I lo (constant .join) (constant .joinComm)
  (fun _ => Relative.Lattice.joinB) T
def endAt := Glue36.endAt I hi (constant .join) (constant .joinComm)
  (fun _ => Relative.Lattice.joinH) T
def law := Path.law I lo hi A W r seg
def goal := Path.conclusion I lo hi TT.simplex A W r seg T beginAt hi endAt
def head := evaluate (evaluate (evaluate Path.op (I 0) (lo 0)) (hi 0) (.basic .intervalSet))
  shape Triangle39.shapeSetOp
def first := evaluate head (A 3) (W 3)
def test := evaluate first (r 0) (seg 3)

def ready := all I fun x => all (eq x (app seg lo)) fun p => all I fun y =>
  all (eq (app seg hi) y) (Path.conclusion I lo hi TT.simplex A W r seg x p y)
variable (Γ : Env)
theorem hA : Judges (stage Γ) (A 3) (arrow TT.simplex 3) :=
  ((Judges.here (Γ:=Γ) (a:=L)).wk V).wk _
theorem hW : Judges (stage Γ) (W 3) (M A 3) :=
  (Judges.here (Γ:=Γ.bind L) (a:=V)).wk _
theorem hT : Judges (stage Γ) (T 3) (I 3) := .here
theorem segTyped : Judges (stage Γ) (seg 3) (arr I I 3) :=
  .lam (.basic .interval) (((Judges.basic .join).applyFn ((hT Γ).wk _)).applyFn .here)
theorem rTyped (Δ : Env) : Judges Δ (r 0) (arr I (arr I TT.simplex) 0) := by
  exact .lam (.basic .interval) (Triangle39.straightTyped (t:=.var 0) (Γ:=Δ.bind Triangle.I) .here)
theorem testTyped : Judges (stage Γ) test (arr law ready 3) := by
  have p := specialize Path.ready (stage Γ)
  have v := ((p.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have u := ((v.app (.basic .intervalSet)).app (shapeTyped _)).app (shapeSet _)
  have t := (u.app (hA Γ)).app (hW Γ)
  exact (t.app (rTyped _)).app (segTyped Γ)
end Open
end RSTT.FlatParameters.Derivation.AdjustedTransport
