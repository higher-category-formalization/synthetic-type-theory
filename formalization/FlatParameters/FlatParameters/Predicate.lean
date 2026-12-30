import FlatParameters.DependentTiny
import FlatParameters.DisplayPower

/-! The left side is a section of the same raw family as the classifier
code. Compute it without changing the endpoint in the homotopy fiber. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ : Env} {x y p h : Expr} {i : Nat}

def predicate (y p : Expr) := Expr.bind .lam y (transpose y (Display.eval p))

theorem predicateTyped (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p (y.power.fn (.univ i))) :
    Judges Γ (predicate y p) (y.fn (.univ i)) := by
  have t := transposeTyped hy (Display.evalTyped hp)
  rw [Nat.max_self] at t
  exact .lam hy.fromLock t

theorem predicateBeta (y p t : Expr) :
    Conv (.two .app (predicate y p) t) (transposeAt y (Display.eval p) t) := by
  rw [← transpose_inst]
  exact .beta

theorem sub_predicate (s : Sub) (y p : Expr) :
    sub s (predicate y p) = predicate (sub s y) (sub s p) := by
  have e : lift (lift s) ∘ up Nat.succ = rename (up Nat.succ) ∘ lift s := by
    funext j
    cases j with
    | zero => rfl
    | succ j =>
      simp only [Function.comp_apply,up,lift,ren_wk,rename_succ]
  simp only [predicate,transpose,sub,sub_wk,transpose_sub,ren_sub,e,← sub_ren,Display.eval]
  rfl

theorem wk_predicate (y p : Expr) :
    (predicate y p).wk 0 = predicate (y.wk 0) (p.wk 0) := by
  simp only [wk_subst,sub_predicate]

theorem fiberPoint {a f v w : Expr} (e : Conv v w) : Conv (fiber a f v) (fiber a f w) := by
  exact .bind (.refl _) (.two (.refl _) (by simpa only [rename_succ] using e.ren Nat.succ))

theorem sectionConversion (x y p h : Expr) :
    Conv (upperLifts x y (Display.total y.power p) (Display.fst y.power p) h)
      (Display.sections x (predicate y p) h) := by
  unfold upperLifts lifts Display.sections Display.sectionBody
  apply Conv.bind (.refl _)
  rw [wk_predicate,wk_after]
  apply Conv.trans _ (predicateBeta _ _ _).symm
  rw [wk_subst (onMaps _ _ _),maps_sub,← wk_subst,← wk_subst,← wk_subst,
    Display.wk_total,Display.wk_fst,wk_power, Expr.wk,Display.wk_total,wk_power]
  apply fiberPoint
  have k : (unitAt y).wk 0 = unitAt (y.wk 0) := by simp only [wk_subst,unit_sub]
  rw [k]
  exact afterBeta _ _ _ _

end RSTT.FlatParameters.Transpose
