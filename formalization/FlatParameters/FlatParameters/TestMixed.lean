import FlatParameters.TestIteration
import FlatParameters.MixedCubes

/-! Propositionality when the input family takes values one universe
below the base. After the first transposition both levels coincide. -/
namespace RSTT.FlatParameters.Mixed
open TT LICS.Mode
variable {Γ : Env} {x y p h c : Expr} {i : Nat}

def product (i : Nat) (x p h c : Expr) :=
  Test.via x p h c (atFamily i x (.bind .lam x (Display.sectionBody p h)))

theorem productTyped (hx : Judges Γ x (.univ (i+1))) (hp : Judges Γ p (y.fn (.univ i)))
    (hh : Judges Γ h (x.fn y)) (hc : Judges Γ c (Test.pointwise y p)) :
    Judges Γ (product i x p h c) (Test.prop (Display.sections x p h)) :=
  Test.viaTyped hx hp hh hc (atFamilyTyped hx (.lam hx (Display.sectionBodyTyped hp hh)))

def selectedProof (i : Nat) (x y p h c : Expr) :=
  Test.pull (i+1) (i+1) (.one .flat (Transpose.selected x y p h)) (dependent i x y p h)
    (Test.flatProof (Display.powered x p h) (product i x.power p (powMap x h) c))

def testProof (i : Nat) (y p c : Expr) :=
  let q := Transpose.predicate y p
  selectedProof i (Test.space y q) y p (Test.index y q) c

def predicateProof (i : Nat) (y p c : Expr) :=
  Test.result (i+1) (i+1) y (Transpose.predicate y p) (testProof i y p c)

section
variable (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock flat) p (y.power.fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise y.power p))
include hy hp hc

theorem selectedProp (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (selectedProof i x y p h c)
      (Test.prop (.one .flat (Transpose.selected x y p h))) := by
  have hs := selectedTyped hx hy hp hh
  have hv := Display.poweredTyped hx hp hh
  rw [Nat.max_eq_left (Nat.le_succ _)] at hv
  have he := intervalSections hx hy hp hh
  have k := productTyped hx.power hp (powerAction hx hh) hc
  exact Test.pullTyped (.flat hs) (.flat hv) he (Test.flatProp hv (Test.poweredFrom hx hp hh k))

theorem testProp : Judges Γ (testProof i y p c) (Test.test y (Transpose.predicate y p)) := by
  have hq := predicateTyped hy.again hp.again
  have hx := Test.spaceTyped hy hq
  rw [Nat.max_self] at hx
  exact selectedProp hy hp hc hx (Test.indexTyped hy hq)

theorem predicateProp :
    Judges Γ (predicateProof i y p c) (Test.pointwise y (Transpose.predicate y p)) :=
  Test.resultTyped hy (predicateTyped hy.again hp.again) (testProp hy hp hc)

end

def iteratedProof (i : Nat) : Nat → Expr → Expr → Expr → Expr
| 0, y, p, c => predicateProof i y p c
| n+1, y, p, c => Test.predicateProof (i+1) y (Transpose.iterated (n+1) y.power p)
    (iteratedProof i n y.power p c)

theorem iteratedProp (n : Nat) (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock flat) p ((Transpose.cubes (n+1) y).fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise (Transpose.cubes (n+1) y) p)) :
    Judges Γ (iteratedProof i n y p c) (Test.pointwise y (Transpose.iterated (n+1) y p)) := by
  induction n generalizing Γ y with
  | zero => exact predicateProp hy hp hc
  | succ n ih =>
    exact Test.predicateProp hy (iterate n hy.power.again hp.again)
      (ih hy.power.again hp.again hc.again)

def propTerm (i n : Nat) (y p c : Expr) :=
  sub (Test.args y p c) (iteratedProof i n (.var 2) (.var 1) (.var 0))

theorem sub_propTerm (s : Sub) (i n : Nat) (y p c : Expr) :
    sub s (propTerm i n y p c) = propTerm i n (sub s y) (sub s p) (sub s c) := by
  rw [propTerm,sub_sub,Test.sub_args]
  rfl

theorem propTermTyped (n : Nat) (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock flat) p ((Transpose.cubes (n+1) y).fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise (Transpose.cubes (n+1) y) p)) :
    Judges Γ (propTerm i n y p c) (Test.pointwise y (Transpose.iterated (n+1) y p)) := by
  have k := iteratedProp n (Test.varY (i+1) i (n+1)) (Test.varP (i+1) i (n+1))
    (Test.varC (i+1) i (n+1))
  have t := k.replace (Test.argsOK (n+1) hy hp hc)
  rw [Test.sub_pointwise,Transpose.sub_iterated] at t
  exact t

end RSTT.FlatParameters.Mixed
