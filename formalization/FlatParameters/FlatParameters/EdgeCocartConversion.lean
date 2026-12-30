import FlatParameters.EdgeCocartArguments

/-! Compare the composite path with transport over the bottom-left vertex. -/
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
def rawBoundary := FixedHorn.cocartAt model.i model.b model.m model.v self model.r fam (edge model sec)
theorem inputTyped (Γ : Env) : Judges (env Γ) boundary (.univ 0) :=
  checkedHere (x:=rawBoundary 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
def R := restriction actual same A
def E := edge actual X
def S := FixedHorn.source (rim actual A) (triangles actual A) R E
def T := Form.fiber (lines actual A) (atDiag actual A) (app (atBottom actual A) E)
def L := FixedHorn.rho (rim actual A) (triangles actual A) R E
def K := front (baseAt actual A) (sides actual A) (lines actual A)
  (atBottom actual A) (atDiag actual A) E
def map := compose S K L
theorem sourceBeta : Conv (S 2) D := ((conversion _ _ 60).get (by decide +kernel)).down
theorem targetBeta : Conv (T 2) W := ((conversion _ _ 60).get (by decide +kernel)).down
theorem mapBeta : Conv (map 2) p := ((conversion _ _ 60).get (by decide +kernel)).down
theorem resultBeta : Conv (statement 2) (boundary.fn (invertible D W p)) :=
  .bind (.refl _) (convWk (GluingHorn.mapCongr sourceBeta targetBeta mapBeta))

end Cocart

end RSTT.FlatParameters.Derivation.EdgeComposition.Outer
