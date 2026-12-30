import FlatParameters.Cubes

/-! The dependent interval comparison iterated in all finite dimensions. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ : Env} {x y p h : Expr} {i : Nat}

def comparisonAt (i : Nat) : Nat → Expr → Expr → Expr → Expr → Expr
| 0, x, _, p, h => Equiv.identity i (.one .flat (Display.sections x p h))
| n+1, x, y, p, h =>
  let q := iterated n y.power p
  let s := Display.sections x (predicate y q) h
  let t := Display.sections x.power q (powMap x h)
  let v := tested n x.power p (powMap x h)
  Equiv.compose i i (.one .flat s) (.one .flat t) (.one .flat v)
    (dependent i x y q h) (comparisonAt i n x.power y.power p (powMap x h))

theorem cubeSections (n : Nat) (hx : Judges (Γ.lock flat) x (.univ i))
    (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p ((cubes n y).fn (.univ i)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (comparisonAt i n x y p h)
      (equivType (.one .flat (Display.sections x (iterated n y p) h))
        (.one .flat (tested n x p h))) := by
  induction n generalizing x y h with
  | zero =>
    have u := testedTyped 0 hx hp hh
    rw [Nat.max_self] at u
    exact Equiv.identityTyped (.flat u)
  | succ n ih =>
    have q := iteratedTyped n hy.power.again hp.again
    have e := selectedTyped hx hy q hh
    have k := powerAction hx hh
    have t := Display.sectionsTyped hx.power q k
    have v := testedTyped n hx.power hp k
    rw [Nat.max_self] at t v
    have a := (intervalSections hx hy q hh).conv (equivTyped (.flat e) (.flat t))
      (equivCongr (.refl _) (.one (powered_eq _ _ _)))
    exact Equiv.composeTyped (.flat e) (.flat t) (.flat v) a (ih hx.power hy.power hp k)

end RSTT.FlatParameters.Transpose
