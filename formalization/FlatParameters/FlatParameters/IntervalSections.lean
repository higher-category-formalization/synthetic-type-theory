import FlatParameters.Predicate

/-! The interval instance of the dependent equivalence of LICS Lemma 10.
It keeps arbitrary witness types at one universe level. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ : Env} {x y p h : Expr} {i : Nat}

def selected (x y p h : Expr) := Display.sections x (predicate y p) h

def dependent (i : Nat) (x y p h : Expr) :=
  let d := Display.total y.power p
  let f := Display.fst y.power p
  let l := upperLifts x y d f h
  let r := lowerLifts x d f h
  let v := Display.powered x p h
  let e := Display.comparison i x.power y.power p (powMap x h)
  Equiv.compose i i (.one .flat l) (.one .flat r) (.one .flat v)
    (lifted i x y d f h) (FlatEquiv.map i i r v e)

section
variable (hx : Judges (Γ.lock flat) x (.univ i)) (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p (y.power.fn (.univ i))) (hh : Judges (Γ.lock flat) h (x.fn y))

include hx hy hp hh
theorem selectedTyped : Judges (Γ.lock flat) (selected x y p h) (.univ i) := by
  have t := Display.sectionsTyped hx (predicateTyped hy.again hp.again) hh
  rw [Nat.max_self] at t
  exact t

theorem intervalSections :
    Judges Γ (dependent i x y p h)
      (equivType (.one .flat (selected x y p h)) (.one .flat (Display.powered x p h))) := by
  have hd := Display.totalTyped hy.power hp
  rw [Nat.max_self] at hd
  have hf := Display.fstTyped hy.power hp
  have hl := upperLiftsTyped hd hy hf hx hh
  have hr := lowerLiftsTyped hd hy hf hx hh
  have hv := Display.poweredTyped hx hp hh
  rw [Nat.max_self] at hv
  have finish := FlatEquiv.mapTyped hr hv (Display.poweredComparison hx hy hp hh)
  have w := Equiv.composeTyped (.flat hl) (.flat hr) (.flat hv)
    (liftedTyped hd hy hf hx hh) finish
  exact w.conv (equivTyped (.flat (selectedTyped hx hy hp hh)) (.flat hv))
    (equivCongr (.one (sectionConversion x y p h)) (.refl _))
end

end RSTT.FlatParameters.Transpose
