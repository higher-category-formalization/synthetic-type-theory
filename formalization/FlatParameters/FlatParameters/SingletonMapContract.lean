import FlatParameters.SingletonMapLines
import FlatParameters.Diagram38Center

/-! A contraction supplies the required paths on every interval line. In particular the singleton based at the interval has this property. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Base
def rule := all (U 0) fun i => all i fun b => all (U 1) fun x => all x fun c =>
  arr (all x (eq c)) (Lines.stationary i b x)
def proof := lam (U 0) fun i => lam i fun b => lam (U 1) fun x => lam x fun c =>
  lam (all x (eq c)) fun p => lam (arr i x) fun v => lam i fun j =>
    let y := app v b
    chain 1 x y c (app v j) (back 1 x c y (app p y)) (app p (app v j))
theorem proofChecked : Every .empty (proof 0) (rule 0) :=
  validate (by unfold accepts; decide +kernel)
def walk (x c : Expr) := Expr.bind .pi x (identAt c)
def lines (x : Expr) := Expr.bind .pi x.power (all I (fun j =>
  eq (app (free 0) lo) (app (free 0) j)) 1)
def onCenter (x : Expr) := Expr.bind .pi x ((walk (x.wk 0) (.var 0)).fn (lines (x.wk 0)))
def derive (x c p : Expr) := Expr.two .app
  (evaluate (evaluate (proof 0) (.basic .interval) (.basic .lo)) x c) p
theorem sub_walk (s : Sub) (x c : Expr) : sub s (walk x c) = walk (sub s x) (sub s c) := by
  simp only [walk,identAt,sub,sub_wk]
  rfl
theorem sub_lines (s : Sub) (x : Expr) : sub s (lines x) = lines (sub s x) := by
  rw [lines,sub,Expr.power,sub_fn]
  rfl
theorem sub_onCenter (s : Sub) (x : Expr) : sub s (onCenter x) = onCenter (sub s x) := by
  simp only [onCenter,sub,sub_fn,sub_walk,sub_lines,sub_wk]
  rfl
theorem deriveTyped {Γ : Env} {x c p : Expr} (hx : Judges Γ x (.univ 1))
    (hc : Judges Γ c x) (hp : Judges Γ p (walk x c)) :
    Judges Γ (derive x c p) (lines x) := by
  have u : Judges Γ (evaluate (proof 0) (.basic .interval) (.basic .lo))
      (.bind .pi (.univ 1) (onCenter (.var 0))) :=
    ((proofChecked.closed 0 Γ).app (.basic .interval)).app (.basic .lo)
  have v := u.app hx
  rw [← sub_replace,sub_onCenter] at v
  change Judges Γ _ (onCenter x) at v
  have q := v.app hc
  rw [← sub_replace,sub_fn,sub_walk,sub_lines,sub_replace,Expr.sub_wk] at q
  exact q.applyFn hp
end Base

end RSTT.FlatParameters.Derivation.SingletonMap
