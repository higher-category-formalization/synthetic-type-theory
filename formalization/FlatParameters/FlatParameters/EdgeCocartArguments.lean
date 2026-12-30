import FlatParameters.EdgeCocartFiber
import FlatParameters.EdgeScope

/-! Read the two side evaluations in the open square. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Outer
open TT TT.Form TT.Induction Disjunction
open Promotion
open Promotion.Geometry (edges)
open ShortEdges (Frame actual)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Cocart
open Matching (model fam sec self)
def baseAt (d : Frame) (a : Form) := two a d.b d.b
def sides (d : Frame) (a : Form) := Extension.sideType d.i d.b a
def lines (d : Frame) (a : Form) := Extension.diagonalType d.i a
def atBottom (d : Frame) (a : Form) := Extension.sideAt d.i d.b a
def atDiag (d : Frame) (a : Form) := Extension.diagonalAt d.i d.b a
def rim (d : Frame) (a : Form) :=
  edges (sides d a) (lines d a) (atBottom d a) (atDiag d a)
def restriction (d : Frame) (r a : Form) :=
  Geometry.restrict d.i d.b d.m d.v r d.r a
def statement := rule (baseAt actual A) (sides actual A) (lines actual A)
  (atBottom actual A) (atDiag actual A) (edge actual X) (triangles actual A) (restriction actual same A)

theorem baseReady (Γ : Env) : Judges (env Γ) (baseAt actual A 2) (.univ 0) :=
  checkedHere (x:=baseAt model fam 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem sidesReady (Γ : Env) : Judges (env Γ) (sides actual A 2) (.univ 0) :=
  checkedHere (x:=sides model fam 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem linesReady (Γ : Env) : Judges (env Γ) (lines actual A 2) (.univ 0) :=
  checkedHere (x:=lines model fam 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem bottomReady (Γ : Env) :
    Judges (env Γ) (atBottom actual A 2) (arr (sides actual A) (baseAt actual A) 2) :=
  checkedHere (x:=atBottom model fam 8)
    (t:=arr (sides model fam) (baseAt model fam) 8) Γ (by unfold valid; decide +kernel)
theorem diagReady (Γ : Env) :
    Judges (env Γ) (atDiag actual A 2) (arr (lines actual A) (baseAt actual A) 2) :=
  checkedHere (x:=atDiag model fam 8)
    (t:=arr (lines model fam) (baseAt model fam) 8) Γ (by unfold valid; decide +kernel)
theorem edgeReady (Γ : Env) : Judges (env Γ) (edge actual X 2) (sides actual A 2) :=
  checkedHere (x:=edge model sec 8) (t:=sides model fam 8) Γ (by unfold valid; decide +kernel)
theorem triangleReady (Γ : Env) : Judges (env Γ) (triangles actual A 2) (.univ 0) :=
  checkedHere (x:=triangles model fam 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem restrictionReady (Γ : Env) :
    Judges (env Γ) (restriction actual same A 2) (arr (triangles actual A) (rim actual A) 2) :=
  checkedHere (x:=restriction model self fam 8) (t:=arr (triangles model fam) (rim model fam) 8)
    Γ (by unfold valid; decide +kernel)

end Cocart
def cocartOp :=
  evaluate (evaluate (evaluate (evaluate Cocart.op (Cocart.baseAt actual A 2) (Cocart.sides actual A 2))
    (Cocart.lines actual A 2) (Cocart.atBottom actual A 2)) (Cocart.atDiag actual A 2)
    (edge actual X 2)) (triangles actual A 2) (Cocart.restriction actual same A 2)
theorem cocartAtRule (Γ : Env) : Judges (env Γ) cocartOp (Cocart.statement 2) := by
  have u := (((Cocart.typed (env Γ)).app (Cocart.baseReady Γ)).app (Cocart.sidesReady Γ)).app
    (Cocart.linesReady Γ)
  have v := ((u.app (Cocart.bottomReady Γ)).app (Cocart.diagReady Γ)).app (Cocart.edgeReady Γ)
  exact (v.app (Cocart.triangleReady Γ)).app (Cocart.restrictionReady Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition.Outer
