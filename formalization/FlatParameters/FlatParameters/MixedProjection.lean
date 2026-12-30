import FlatParameters.MixedApply
import FlatParameters.UniformSections

/-! A projection with small fibers over a base in the next universe. -/
namespace RSTT.FlatParameters.Mixed
open TT
variable {Γ : Env} {x a p h : Expr} {i : Nat}

def comparison (i : Nat) (x a p h : Expr) :=
  Display.compare (i+1) i (i+1) x a p h
    (Ext.atFamily (i+1) x (.bind .lam x (Display.fiberBody a p h)))
    (atFamily i x (.bind .lam x (Display.sectionBody p h)))

theorem comparisonTyped (hx : Judges Γ x (.univ (i+1))) (ha : Judges Γ a (.univ (i+1)))
    (hp : Judges Γ p (a.fn (.univ i))) (hh : Judges Γ h (x.fn a)) :
    Judges Γ (comparison i x a p h)
      (equivType (Display.indexed x a p h) (Display.sections x p h)) := by
  rw [Display.indexed_eq]
  have u := Display.fiberBodyTyped ha hp hh
  rw [Nat.max_eq_left (Nat.le_succ _)] at u
  exact Display.compareTyped hx ha hp hh (Ext.atFamilyTyped hx (.lam hx u))
    (atFamilyTyped hx (.lam hx (Display.sectionBodyTyped hp hh)))

theorem predicateTyped {y : Expr} (hy : Judges (Γ.lock .flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock .flat) p (y.power.fn (.univ i))) :
    Judges Γ (Transpose.predicate y p) (y.fn (.univ (i+1))) := by
  have t := transposeTyped hy (Display.evalTyped hp)
  rw [Nat.max_eq_left (Nat.le_succ _)] at t
  exact .lam hy.fromLock t

end RSTT.FlatParameters.Mixed
