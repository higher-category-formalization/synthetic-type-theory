import FlatParameters.TestFlat
import FlatParameters.TestResult
import FlatParameters.IntervalSections

/-! Preserve propositionality under the interval transpose. It suffices
to instantiate the section comparison at the projection from triples.
The test parameters are defined in the flat context. -/
namespace RSTT.FlatParameters.Test
open TT LICS.Mode
variable {Γ : Env} {x y p h c : Expr} {i : Nat}

def selectedProof (i : Nat) (x y p h c : Expr) :=
  pull i i (.one .flat (Transpose.selected x y p h)) (Transpose.dependent i x y p h)
    (flatProof (Display.powered x p h) (product i x.power p (powMap x h) c))

def testProof (i : Nat) (y p c : Expr) :=
  let q := Transpose.predicate y p
  selectedProof i (space y q) y p (index y q) c

def predicateProof (i : Nat) (y p c : Expr) :=
  result i i y (Transpose.predicate y p) (testProof i y p c)

section
variable (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p (y.power.fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (pointwise y.power p))
include hy hp hc

theorem selectedProp (hx : Judges (Γ.lock flat) x (.univ i))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (selectedProof i x y p h c) (prop (.one .flat (Transpose.selected x y p h))) := by
  have hs := Transpose.selectedTyped hx hy hp hh
  have hv := Display.poweredTyped hx hp hh
  rw [Nat.max_self] at hv
  have he := Transpose.intervalSections hx hy hp hh
  exact pullTyped (.flat hs) (.flat hv) he (flatProp hv (poweredProp hx hp hh hc))

theorem testProp : Judges Γ (testProof i y p c) (test y (Transpose.predicate y p)) := by
  have hq := Transpose.predicateTyped hy.again hp.again
  have hx := spaceTyped hy hq
  rw [Nat.max_self] at hx
  exact selectedProp hy hp hc hx (indexTyped hy hq)

theorem predicateProp :
    Judges Γ (predicateProof i y p c) (pointwise y (Transpose.predicate y p)) :=
  resultTyped hy (Transpose.predicateTyped hy.again hp.again) (testProp hy hp hc)

end
end RSTT.FlatParameters.Test
