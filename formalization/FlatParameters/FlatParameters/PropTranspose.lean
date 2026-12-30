import FlatParameters.PropSections

/-! Lemma 10 with the HProp code, at a common level for X, Y and
the types underlying the input propositions. -/
namespace RSTT.FlatParameters.HProp
open TT LICS.Mode Transpose
variable {Γ : Env} {x y f h : Expr} {i : Nat}

def lifted (i n : Nat) (y f : Expr) :=
  let a := cubes n y
  let p := values a f
  combine i y (iterated n y p) (Test.uniform i n y p (proof a f))

def comparison (i n : Nat) (x y f h : Expr) :=
  comparisonTerm i n x y (values (cubes n y) f) h

theorem sub_lifted (s : Sub) (i n : Nat) (y f : Expr) :
    sub s (lifted i n y f) = lifted i n (sub s y) (sub s f) := by
  simp only [lifted,sub_combine,sub_iterated,Test.sub_uniform,sub_proof,sub_values,sub_cubes]

theorem sub_comparison (s : Sub) (i n : Nat) (x y f h : Expr) :
    sub s (comparison i n x y f h) =
      comparison i n (sub s x) (sub s y) (sub s f) (sub s h) := by
  simp only [comparison,Transpose.sub_comparison,sub_values,sub_cubes]

theorem liftedTyped (n : Nat) (hy : Judges (Γ.lock flat) y (.univ i))
    (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i))) :
    Judges (Γ.lock flat) (lifted i n y f) (y.fn (code i)) := by
  have ha := cubesTyped n hy
  have hp := valuesTyped ha hf
  exact combineTyped hy (iteratedTyped n hy.again hp.again)
    (Test.uniformTyped n hy.again hp.again (proofTyped ha hf).again)

theorem comparisonTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ i))
    (hy : Judges (Γ.lock flat) y (.univ i)) (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (comparison i n x y f h) (comparisonType n x f (lifted i n y f) h) := by
  have ha := cubesTyped n hy
  have hp := valuesTyped ha hf
  exact via n hx hy hf hh (iteratedTyped n hy.again hp.again)
    (Test.uniformTyped n hy.again hp.again (proofTyped ha hf).again)
    (comparisonTermTyped n hx hy hp hh)

end RSTT.FlatParameters.HProp
