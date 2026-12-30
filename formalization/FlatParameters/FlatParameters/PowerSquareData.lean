import FlatParameters.PowerNamed

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Transpose TotalContraction


def over (a v : Expr) := Expr.bind .pi (.basic .interval)
  (.two .app (a.wk 0) (Display.eval v))
def lines (x a : Expr) := Expr.bind .lam x.power (over (a.wk 0) (.var 0))
def bottom (z : Expr) := Expr.bind .lam (.basic .interval) (.one .fst (Display.eval z))
def top (z : Expr) := Expr.bind .lam (.basic .interval) (.one .snd (Display.eval z))
def comparison (x a : Expr) := Expr.bind .lam (Display.total x a).power
  (.pack ((Display.total x.power (lines x a)).wk 0) (bottom (.var 0)) (top (.var 0)))
def compatible (x a : Expr) :=
  invertible (Display.total x a).power (Display.total x.power (lines x a)) (comparison x a)
def compatibleAt (x : Expr) :=
  Expr.bind .pi (x.fn (.univ 0)) (compatible (x.wk 0) (.var 0))
def operate (f v : Expr) := Expr.bind .lam (.basic .interval)
  (.two .app (.two .app ((f.wk 0).wk 0) (Display.eval (v.wk 0))) (Display.eval (.var 0)))
def send (x a f : Expr) := Expr.bind .lam x.power
  (.bind .lam (over (a.wk 0) (.var 0)) (operate (f.wk 0) (.var 0)))

theorem sub_over (s : Sub) (a v : Expr) :
    sub s (over a v) = over (sub s a) (sub s v) := by
  simp only [over,Display.eval,sub,sub_wk]; rfl
theorem sub_lines (s : Sub) (x a : Expr) :
    sub s (lines x a) = lines (sub s x) (sub s a) := by
  simp only [lines,sub_over,sub,Expr.power,sub_fn,sub_wk]; rfl
theorem sub_comparison (s : Sub) (x a : Expr) :
    sub s (comparison x a) = comparison (sub s x) (sub s a) := by
  simp only [comparison,top,bottom,Display.eval,sub,sub_wk,Display.sub_total,
    sub_lines,Expr.power,sub_fn]; rfl
theorem sub_compatible (s : Sub) (x a : Expr) :
    sub s (compatible x a) = compatible (sub s x) (sub s a) := by
  simp only [compatible,sub_invertible,sub_comparison,Display.sub_total,sub_lines,Expr.power,sub_fn,sub]
theorem sub_compatibleAt (s : Sub) (x : Expr) :
    sub s (compatibleAt x) = compatibleAt (sub s x) := by
  simp only [compatibleAt,sub_compatible,sub,sub_fn,sub_wk]; rfl
theorem sub_send (s : Sub) (x a f : Expr) :
    sub s (send x a f) = send (sub s x) (sub s a) (sub s f) := by
  simp only [send,operate,Display.eval,sub_wk,sub,sub_over,Expr.power,sub_fn]; rfl

variable {Γ : Env} {x a f v : Expr} {n : Nat}
theorem compatibleTyped (hn : n ≤ 1) (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0))) :
    ∃ p, Judges Γ p (compatible x a) := by
  have k : Judges Γ (.two .app (namedOp n) (.basic .interval))
      (.bind .pi (.univ n) (compatibleAt (.var 0))) :=
    (namedTyped Γ n hn).app (.basic .interval)
  have l := k.app hx
  rw [← sub_replace,sub_compatibleAt] at l
  change Judges Γ _ (compatibleAt x) at l
  have r := l.app ha
  rw [← sub_replace,sub_compatible,GlueLift.cancel] at r
  exact ⟨_,r⟩

end PowerSplit
end RSTT.FlatParameters.Derivation
