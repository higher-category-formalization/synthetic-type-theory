import FlatParameters.PowerOpen

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Transpose TotalContraction


open RelativeGluing (Map mapping)
variable {Γ : Env} {x a b f v y j : Expr} {n : Nat}
theorem wk_over (a v : Expr) :
    (over a v).wk 0 = over (a.wk 0) (v.wk 0) := by simp only [wk_subst,sub_over]
theorem wk_lines (x a : Expr) :
    (lines x a).wk 0 = lines (x.wk 0) (a.wk 0) := by simp only [wk_subst,sub_lines]

theorem atIndex (hy : Judges Γ y (over a v)) (hj : Judges Γ j (.basic .interval)) :
    Judges Γ (.two .app y j) (.two .app a (.two .app v j)) := by
  have h := hy.app hj
  simp only [Display.eval,Expr.subst,Expr.sub_wk] at h
  exact h

theorem actionAt (hv : Judges Γ v x.power)
    (ha : Judges Γ a (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b)) :
    Judges Γ (.bind .lam (over a v) (operate f v)) ((over a v).fn (over b v)) := by
  let i := Expr.basic .interval
  let t := over a v
  have w := Detection.wkPower (Detection.wkPower hv t) i
  have y := (Judges.here (Γ:=Γ) (a:=t)).wk i
  unfold t at y
  rw [wk_over,wk_over] at y
  have z := atIndex y .here
  have k := (mapping (wkMap (wkMap hf t) i) (w.applyFn .here)).applyFn z
  rw [Expr.fn,wk_over]
  exact .lam (overTyped ha hv) (.lam (.basic .interval) k)

theorem sendTyped (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b)) :
    Judges Γ (send x a f) (Map x.power (lines x a) (lines x b)) := by
  let w := x.power
  have k := Judges.here (Γ:=Γ) (a:=x.power)
  rw [wk_power] at k
  have r := actionAt k (ha.wkFn w) (wkMap hf w)
  have s := ((linesTyped (hx.wk w) (ha.wkFn w)).applyFn k).fn
    ((linesTyped (hx.wk w) (hb.wkFn w)).applyFn k)
  rw [Map, Display.eval,Display.eval,wk_lines,wk_lines]
  exact .lam hx.power (r.conv s (.bind (linesBeta _ _ _).symm (convWk (linesBeta _ _ _).symm)))

end PowerSplit
end RSTT.FlatParameters.Derivation
