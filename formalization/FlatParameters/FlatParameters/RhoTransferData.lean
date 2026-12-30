import FlatParameters.RhoSquareComparison

/-! The ordinary-to-displayed pullback comparison and its path over the fixed edge. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Square
open Family (arrows)

open Pullback.Standard (bottom)
def across (n : Nat) := onPullback n (atStage (Ordinary.over n))
def overArrow (n : Nat) := lam space fun q =>
  app (atStage (pathTerm n)) (fst (snd q))
def overSpec (n : Nat) :=
  Pullback.Standard.Use.commute space (across n) bottom front

namespace Branch
open Pullback.Standard.Variables (checkAfter)
open Ordinary.Parameters (a b l f e d r k v u h)
def actual (n : Nat) := transfer n a b l Ordinary.Parameters.c f e d r k
def src := pull a Ordinary.Parameters.c d r
def dst := pull b Ordinary.Parameters.c e r
def arrowPath := lam src fun q => app h (fst (snd q))
def law (n : Nat) := Pullback.Standard.Use.commute src (actual n) (labeled b Ordinary.Parameters.c e r v) (labeled a Ordinary.Parameters.c d r u)
theorem assigned0 (Γ : Env) : SubOK (Ordinary.Parameters.context 0).env (stage Γ 0) (Ordinary.Parameters.args 0) :=
  Ordinary.Parameters.assignment Γ 0
    (Fibers.markedTyped0 _) (hornsTyped0 Γ) (Pullback.Standard.Variables.baseTyped0 Γ)
    (Pullback.Standard.Variables.displayTyped0 Γ) (decomposeTyped0 Γ) (projectionTyped0 Γ)
    (Pullback.Standard.Variables.resTyped0 Γ) (overTyped0 Γ) (decomposeEquiv0 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 0 (Pullback.Standard.Variables.baseTyped0 Γ)
      (Pullback.Standard.Variables.displayTyped0 Γ) (Pullback.Standard.Variables.sectionTyped0 Γ))
    (firstEdge0 Γ)
theorem acrossTyped0 (Γ : Env) :
    Judges (stage Γ 0) (across 0 5) (arr space Pullback.Standard.target 5) := by
  have q := checkAfter (u:=actual 0 15) (t:=arr src dst 15) (Ordinary.Parameters.context 0) (assigned0 Γ) (by decide +kernel)
  refine At.cast q ?_ ?_ <;> decide +kernel
theorem arrowTyped0 (Γ : Env) : Judges (stage Γ 0) (overArrow 0 5) (overSpec 0 5) := by
  have q := checkAfter (u:=arrowPath 15) (t:=law 0 15) (Ordinary.Parameters.context 0) (assigned0 Γ) (by decide +kernel)
  refine At.cast q ?_ ?_ <;> decide +kernel
theorem assigned1 (Γ : Env) : SubOK (Ordinary.Parameters.context 1).env (stage Γ 1) (Ordinary.Parameters.args 1) :=
  Ordinary.Parameters.assignment Γ 1
    (Fibers.markedTyped1 _) (hornsTyped1 Γ) (Pullback.Standard.Variables.baseTyped1 Γ)
    (Pullback.Standard.Variables.displayTyped1 Γ) (decomposeTyped1 Γ) (projectionTyped1 Γ)
    (Pullback.Standard.Variables.resTyped1 Γ) (overTyped1 Γ) (decomposeEquiv1 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 1 (Pullback.Standard.Variables.baseTyped1 Γ)
      (Pullback.Standard.Variables.displayTyped1 Γ) (Pullback.Standard.Variables.sectionTyped1 Γ))
    (firstEdge1 Γ)
theorem acrossTyped1 (Γ : Env) :
    Judges (stage Γ 1) (across 1 5) (arr space Pullback.Standard.target 5) := by
  have q := checkAfter (u:=actual 1 15) (t:=arr src dst 15) (Ordinary.Parameters.context 1) (assigned1 Γ) (by decide +kernel)
  refine At.cast q ?_ ?_ <;> decide +kernel
theorem arrowTyped1 (Γ : Env) : Judges (stage Γ 1) (overArrow 1 5) (overSpec 1 5) := by
  have q := checkAfter (u:=arrowPath 15) (t:=law 1 15) (Ordinary.Parameters.context 1) (assigned1 Γ) (by decide +kernel)
  refine At.cast q ?_ ?_ <;> decide +kernel
end Branch
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
