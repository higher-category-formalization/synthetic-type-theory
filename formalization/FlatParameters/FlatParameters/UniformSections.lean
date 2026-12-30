import FlatParameters.FlatInputs

/-! Instantiate a single derivation and reindex the resulting proof itself. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ : Env} {x y p h : Expr} {i : Nat}

def comparisonTerm (i n : Nat) (x y p h : Expr) :=
  sub (args x y p h) (universal i n)

theorem sub_statement (s : Sub) (n : Nat) (x y p h : Expr) :
    sub s (statement n x y p h) =
      statement n (sub s x) (sub s y) (sub s p) (sub s h) := by
  simp only [statement,tested,sub_equivType,sub,Display.sub_sections,sub_cubes,sub_iterated,sub_act]

theorem sub_comparison (s : Sub) (i n : Nat) (x y p h : Expr) :
    sub s (comparisonTerm i n x y p h) =
      comparisonTerm i n (sub s x) (sub s y) (sub s p) (sub s h) := by
  have v : sub s ∘ args x y p h = args (sub s x) (sub s y) (sub s p) (sub s h) := by
    funext j
    match j with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  rw [comparisonTerm,sub_sub,v]
  rfl

theorem comparisonTermTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ i))
    (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p ((cubes n y).fn (.univ i)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (comparisonTerm i n x y p h) (statement n x y p h) := by
  have t := (universalTyped i n).replace (argsOK n hx hy hp hh)
  rw [sub_statement] at t
  exact t

end RSTT.FlatParameters.Transpose
