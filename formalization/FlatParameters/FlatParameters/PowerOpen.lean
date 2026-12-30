import FlatParameters.PowerSquareData

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Transpose TotalContraction


variable {Γ : Env} {x a b f v z : Expr} {n : Nat}

theorem overTyped (ha : Judges Γ a (x.fn (.univ 0))) (hv : Judges Γ v x.power) :
    Judges Γ (over a v) (.univ 0) :=
  .pi (.basic .interval) ((ha.wkFn _).applyFn ((hv.wkFn _).applyFn .here))
theorem linesTyped (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (lines x a) (x.power.fn (.univ 0)) := by
  have t := Judges.here (Γ:=Γ) (a:=x.power)
  rw [wk_power] at t
  exact .lam hx.power (overTyped (ha.wkFn _) t)

theorem linesBeta (x a v : Expr) : Conv (.two .app (lines x a) v) (over a v) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_over,GlueLift.cancel]; exact .refl _

theorem entry (hz : Judges Γ z (Display.total x a).power) :
    Judges (Γ.bind (.basic .interval)) (Display.eval z)
      (Display.total (x.wk 0) (a.wk 0)) := by
  rw [← Display.wk_total]
  exact (hz.wkFn _).applyFn .here
theorem bottomTyped (hz : Judges Γ z (Display.total x a).power) :
    Judges Γ (bottom z) x.power :=
  .lam (.basic .interval) (entry hz).fst
theorem topTyped (hz : Judges Γ z (Display.total x a).power) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (top z) (over a (bottom z)) := by
  have k := Display.secondTyped (entry hz)
  have t := (ha.wkFn (.basic .interval)).applyFn (((bottomTyped hz).wkFn _).applyFn .here)
  refine .lam (.basic .interval) (k.conv t (.two (.refl _) (.symm ?_)))
  have eqn : (bottom z).wk 0 = bottom (z.wk 0) := by
    rw [wk_subst (bottom z),wk_subst z]
    simp only [bottom,Display.eval,sub,sub_wk]; rfl
  rw [Display.eval,eqn]
  unfold bottom
  apply Conv.trans .beta
  simp only [Display.eval,Expr.subst,Expr.sub_wk]
  exact .refl _

theorem comparisonTyped (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (comparison x a)
      ((Display.total x a).power.fn (Display.total x.power (lines x a))) := by
  let w := (Display.total x a).power
  have v := Judges.here (Γ:=Γ) (a:=w)
  unfold w at v
  rw [wk_power,Display.wk_total] at v
  have l := linesTyped (hx.wk w) (ha.wkFn w)
  have i := bottomTyped v
  have u := (topTyped v (ha.wkFn w)).conv (l.applyFn i) (linesBeta _ _ _).symm
  have h := Display.pairTyped (hx.wk w).power l i u
  have e : (lines x a).wk 0 = lines (x.wk 0) (a.wk 0) := by simp only [wk_subst,sub_lines]
  rw [comparison,Expr.fn,Display.wk_total,wk_power,e]
  exact .lam (Display.totalTyped hx ha).power h

end PowerSplit
end RSTT.FlatParameters.Derivation
