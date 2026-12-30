import FlatParameters.MixedProjection

/-! The interval comparison when Y is the universe of the witness
types. The type of the transposed witnesses lives one level higher. -/
namespace RSTT.FlatParameters.Mixed
open TT Transpose
variable {Γ : Env} {x y p h : Expr} {i : Nat}

def dependent (i : Nat) (x y p h : Expr) :=
  let d := Display.total y.power p
  let f := Display.fst y.power p
  let l := upperLifts x y d f h
  let r := lowerLifts x d f h
  let v := Display.sections x.power p (powMap x h)
  let e := comparison i x.power y.power p (powMap x h)
  Equiv.compose (i+1) (i+1) (.one .flat l) (.one .flat r) (.one .flat v)
    (lifted (i+1) x y d f h) (FlatEquiv.map (i+1) (i+1) r v e)

section
variable (hx : Judges (Γ.lock .flat) x (.univ (i+1))) (hy : Judges (Γ.lock .flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock .flat) p (y.power.fn (.univ i))) (hh : Judges (Γ.lock .flat) h (x.fn y))

include hx hy hp hh

theorem selectedTyped : Judges (Γ.lock .flat) (selected x y p h) (.univ (i+1)) := by
  have t := Display.sectionsTyped hx (Mixed.predicateTyped hy.again hp.again) hh
  rw [Nat.max_self] at t
  exact t

theorem intervalSections :
    Judges Γ (Mixed.dependent i x y p h)
      (equivType (.one .flat (selected x y p h)) (.one .flat (Display.powered x p h))) := by
  have hd := Display.totalTyped hy.power hp
  rw [Nat.max_eq_left (Nat.le_succ _)] at hd
  have hf := Display.fstTyped hy.power hp
  have hl := upperLiftsTyped hd hy hf hx hh
  have hr := lowerLiftsTyped hd hy hf hx hh
  have hv := Display.sectionsTyped hx.power hp (powerAction hx hh)
  rw [Nat.max_eq_left (Nat.le_succ _)] at hv
  have finish := FlatEquiv.mapTyped hr hv (comparisonTyped hx.power hy.power hp (powerAction hx hh))
  have w := Equiv.composeTyped (.flat hl) (.flat hr) (.flat hv)
    (liftedTyped hd hy hf hx hh) finish
  exact w.conv (equivTyped (.flat (Mixed.selectedTyped hx hy hp hh))
    (.flat (Display.poweredTyped hx hp hh)))
    (equivCongr (.one (sectionConversion x y p h)) (.one (powered_eq _ _ _).symm))

end
end RSTT.FlatParameters.Mixed
