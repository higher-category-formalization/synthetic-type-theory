import FlatParameters.CocartRecord
import FlatParameters.GlobalAt

namespace RSTT.FlatParameters.Cocart
open TT Products Derivation.Promotion.DiagramTest
set_option maxRecDepth 42000
set_option maxHeartbeats 7500000
variable {Γ : Env} {a b p q e x h : Expr}

def U := Expr.univ 1
def goal (a b p q : Expr) := (a.fn (b.fn (equivType p q))).fn
  (equivType (pairOf a (pairOf b p)) (pairOf a (pairOf b q)))
def endAt (a b p : Expr) := Expr.bind .pi U (goal (a.wk 0) (b.wk 0) (p.wk 0) (.var 0))
def middle (a b : Expr) := Expr.bind .pi U (endAt (a.wk 0) (b.wk 0) (.var 0))
def beginAt (a : Expr) := Expr.bind .pi U (middle (a.wk 0) (.var 0))
def repack (a b p q e : Expr) :=
  Expr.two .app (evaluate (evaluate (Derivation.CocartRecord.op 1) a b) p q) e

theorem subGoal (s : Sub) (a b p q : Expr) :
    sub s (goal a b p q) = goal (sub s a) (sub s b) (sub s p) (sub s q) := by
  simp only [goal, sub_fn, sub_equivType, sub_pairOf]
theorem subEndAt (s : Sub) (a b p : Expr) :
    sub s (endAt a b p) = endAt (sub s a) (sub s b) (sub s p) := by
  simp only [endAt,U,sub,subGoal,sub_wk]; rfl
theorem subMiddle (s : Sub) (a b : Expr) :
    sub s (middle a b) = middle (sub s a) (sub s b) := by
  simp only [middle,U,sub,subEndAt,sub_wk]; rfl
theorem subBeginAt (s : Sub) (a : Expr) : sub s (beginAt a) = beginAt (sub s a) := by
  simp only [beginAt,U,sub,subMiddle,sub_wk]; rfl

theorem repackTyped (ha : Judges Γ a U) (hb : Judges Γ b U)
    (hp : Judges Γ p U) (hq : Judges Γ q U)
    (he : Judges Γ e (a.fn (b.fn (equivType p q)))) :
    Judges Γ (repack a b p q e) (equivType (pairOf a (pairOf b p)) (pairOf a (pairOf b q))) := by
  have r : Judges Γ (Derivation.CocartRecord.op 1) (.bind .pi U (beginAt (.var 0))) :=
    Derivation.CocartRecord.opTyped Γ 1
  have m := r.app ha
  rw [← sub_replace, subBeginAt] at m
  change Judges Γ _ (beginAt a) at m
  have v := m.app hb
  rw [← sub_replace, subMiddle, sub_replace, Expr.sub_wk] at v
  change Judges Γ _ (middle a b) at v
  have y := v.app hp
  rw [← sub_replace, subEndAt, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at y
  change Judges Γ _ (endAt a b p) at y
  have t := y.app hq
  rw [← sub_replace, subGoal, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at t
  change Judges Γ _ (goal a b p q) at t
  exact t.applyFn he

end RSTT.FlatParameters.Cocart
