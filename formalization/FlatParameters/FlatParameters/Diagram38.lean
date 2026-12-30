import FlatParameters.Diagram38Forward

/-! The forward map on flat diagrams, with substitution and computation. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def forward (x : Expr) := Expr.one .mapFlat (map x)
def signature (x : Expr) := (Expr.one .flat (input x)).fn (.one .flat (target x))

theorem sub_forward (s : Sub) (x : Expr) : sub s (forward x) = forward (sub s x) := by
  rw [forward,sub,sub_map]; rfl
theorem wk_map (x : Expr) : (map x).wk 0 = map (x.wk 0) := by
  simp only [wk_subst,sub_map]
theorem wk_forward (x : Expr) : (forward x).wk 0 = forward (x.wk 0) := by
  simp only [wk_subst,sub_forward]
theorem forwardTyped {Γ : Env} {x : Expr} (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    Judges Γ (forward x) (signature x) :=
  .mapFlat (mapTyped hx)
theorem forwardBeta (x d : Expr) :
    Conv (FlatPi.app (forward x) d) (.one .introFlat (.two .app (map x) d)) := .mapFlat
theorem forwardAction (x d : Expr) :
    Conv (.one .fst (.one .out (FlatPi.app (forward x) d))) (output x d) :=
  .trans (.one (.trans (.one (forwardBeta x d)) .extract)) (action x d)
end RSTT.FlatParameters.Derivation.Diagram38
