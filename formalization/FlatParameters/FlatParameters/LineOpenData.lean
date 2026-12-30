import FlatParameters.LineStepEndpoints

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace LineInduction
open TotalContraction
open PowerSplit (lines send sub_lines sub_send)
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)

def along (a : Expr) := after (.basic .interval) (a.wk 0) (.var 0)
def ready (w x a b f : Expr) := Expr.bind .pi x.power
  (.two .app (evaluate (w.wk 0) (along a) (along b)) (along f))
def carried (w x a b f : Expr) :=
  (ready w x a b f).fn (ready w x.power (lines x a) (lines x b) (send x a f))
def face (a b f j : Expr) := eachAt (a.wk 0) (b.wk 0) (f.wk 0) (.two .app (.var 0) j)
def endsAt (x a b f : Expr) := Expr.bind .pi x.power
  ((face a b f (.basic .lo)).fn ((face a b f (.basic .hi)).fn
    (testAt (lines x a) (lines x b) (send x a f))))
def detection (w x a b f : Expr) := (ready w x a b f).fn (endsAt x a b f)

theorem sub_along (s : Sub) (a : Expr) :
    sub (lift s) (along a) = along (sub s a) := by
  simp only [along,sub_after,sub_wk,sub]; rfl
theorem sub_ready (s : Sub) (w x a b f : Expr) :
    sub s (ready w x a b f) = ready (sub s w) (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [ready,sub_along,sub_wk,sub,evaluate,Expr.power,sub_fn]
theorem sub_carried (s : Sub) (w x a b f : Expr) :
    sub s (carried w x a b f) = carried (sub s w) (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [carried,sub_fn,sub_ready,sub_lines,sub_send,Expr.power,sub]
theorem sub_endsAt (s : Sub) (x a b f : Expr) :
    sub s (endsAt x a b f) = endsAt (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [endsAt,face,eachAt,sub_invertible,sub_fn,sub_testAt,sub,sub_wk,sub_lines,sub_send,
    Expr.power]; rfl
theorem sub_detection (s : Sub) (w x a b f : Expr) :
    sub s (detection w x a b f) = detection (sub s w) (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [detection,sub_fn,sub_ready,sub_endsAt]

end LineInduction
end RSTT.FlatParameters.Derivation
