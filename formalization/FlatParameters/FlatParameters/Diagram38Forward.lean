import FlatParameters.Diagram38Read

/-! The forward function and its computation on the diagram component. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def atInputs (x d : Expr) := Transpose.add (Transpose.add (fun _ => .univ 0) x) d
def view (x d : Expr) := sub (atInputs x d) (read (.var 1) (.var 0))
def map (x : Expr) := Expr.bind .lam (input x) (view (x.wk 0) (.var 0))
theorem sub_view (s : Sub) (x d : Expr) :
    sub s (view x d) = view (sub s x) (sub s d) := by
  rw [view,view,sub_sub]
  apply congrArg (fun u => sub u _)
  funext i
  match i with
  | 0 | 1 | _+2 => rfl
theorem sub_map (s : Sub) (x : Expr) : sub s (map x) = map (sub s x) := by
  rw [map,map,sub,sub_input,sub_view,sub_wk]
  rfl

variable {Γ : Env} {x d : Expr}
theorem viewTyped (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x)) :
    Judges Γ (view x d) (target x) := by
  let Δ := Env.empty.bind (.univ 1)
  have t : Judges (Δ.bind (input (.var 0))) (.var 0) (input (.var 1)) := by
    have z := Judges.here (Γ:=Δ) (a:=input (.var 0))
    rw [wk_subst,sub_input] at z
    exact z
  have y : Judges (Δ.bind (input (.var 0))) (.var 1) (.univ 1) :=
    (Judges.here (Γ:=.empty) (a:=.univ 1)).wk _
  have h : SubOK (Δ.bind (input (.var 0))) Γ (atInputs x d) := by
    unfold Δ atInputs
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by rw [sub_input]; exact hd)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hx)
    intro i t ρ e
    cases e.1
  have k := (readTyped y t).replace h
  rw [sub_target] at k
  exact k
theorem mapTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (map x) ((input x).fn (target x)) := by
  have z := Judges.here (Γ:=Γ) (a:=input x)
  rw [wk_subst,sub_input,← wk_subst] at z
  rw [Expr.fn,wk_subst,sub_target,← wk_subst]
  exact .lam (inputTyped hx) (viewTyped (hx.wk _) z)

theorem beta (x d : Expr) : Conv (.two .app (map x) d) (view x d) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_view,sub_replace,Expr.sub_wk]
  exact .refl _
theorem viewBeta (x d : Expr) : Conv (.one .fst (view x d)) (output x d) := by
  have t := (readBeta (.var 1) (.var 0)).subst (atInputs x d)
  rw [sub,sub_output] at t
  exact t
theorem action (x d : Expr) : Conv (.one .fst (.two .app (map x) d)) (output x d) :=
  .trans (.one (beta x d)) (viewBeta x d)
end RSTT.FlatParameters.Derivation.Diagram38
