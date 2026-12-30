import FlatParameters.MixedInterval

/-! The innermost interval turns a small-valued predicate into
a predicate at the level of the parameter type. All remaining
transpositions preserve the latter level. -/
namespace RSTT.FlatParameters.Mixed
open TT Transpose
variable {Γ : Env} {x y p h : Expr} {i : Nat}

theorem iterate (n : Nat) (hy : Judges (Γ.lock .flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock .flat) p ((cubes (n+1) y).fn (.univ i))) :
    Judges Γ (iterated (n+1) y p) (y.fn (.univ (i+1))) := by
  induction n generalizing Γ y with
  | zero => exact Mixed.predicateTyped hy hp
  | succ n ih => exact Transpose.predicateTyped hy (ih hy.power.again hp.again)

def smallComparison (i : Nat) : Nat → Expr → Expr → Expr → Expr → Expr
| 0, x, y, p, h => Mixed.dependent i x y p h
| n+1, x, y, p, h =>
  let q := iterated (n+1) y.power p
  let s := selected x y q h
  let t := Display.sections x.power q (powMap x h)
  let v := tested (n+1) x.power p (powMap x h)
  Equiv.compose (i+1) (i+1) (.one .flat s) (.one .flat t) (.one .flat v)
    (Transpose.dependent (i+1) x y q h) (smallComparison i n x.power y.power p (powMap x h))

theorem smallSections (n : Nat) (hx : Judges (Γ.lock .flat) x (.univ (i+1)))
    (hy : Judges (Γ.lock .flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock .flat) p ((cubes (n+1) y).fn (.univ i)))
    (hh : Judges (Γ.lock .flat) h (x.fn y)) :
    Judges Γ (smallComparison i n x y p h) (statement (n+1) x y p h) := by
  induction n generalizing x y h with
  | zero =>
    have t := testedTyped 1 hx hp hh
    exact (Mixed.intervalSections hx hy hp hh).conv
      (equivTyped (.flat (Mixed.selectedTyped hx hy hp hh)) (.flat t))
      (equivCongr (.refl _) (.one (powered_eq _ _ _)))
  | succ n ih =>
    have q := iterate n hy.power.again hp.again
    have e := Transpose.selectedTyped hx hy q hh
    have k := powerAction hx hh
    have t := Display.sectionsTyped hx.power q k
    have v := testedTyped (n+1) hx.power hp k
    rw [Nat.max_self] at t
    rw [Nat.max_eq_left (Nat.le_succ _)] at v
    have a := (Transpose.intervalSections hx hy q hh).conv (equivTyped (.flat e) (.flat t))
      (equivCongr (.refl _) (.one (powered_eq _ _ _)))
    exact Equiv.composeTyped (.flat e) (.flat t) (.flat v) a (ih hx.power hy.power hp k)

end RSTT.FlatParameters.Mixed
