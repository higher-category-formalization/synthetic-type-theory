import FlatParameters.MixedInputs

open RSTT RSTT.TT RSTT.FlatParameters
open RSTT.FlatParameters.Transpose

variable {Γ : Env} {x y a b f g p h : Expr} {i : Nat}

example (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (.univ i))
    (hb : Judges Γ b (.univ i)) (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (x.fn b)) :
    Judges Γ (atParameters i x a b f g)
      (equivType (.bind .pi x (fiber (a.wk 0) (f.wk 0) (.two .app (g.wk 0) (.var 0))))
        (fiber (x.fn a) (post x a f) g)) :=
  atParametersTyped hx ha hb hf hg

example (n : Nat) : Valid (inputs i n) := validInputs i n

example (n : Nat) (hx : Judges (Γ.lock .flat) x (.univ i))
    (hy : Judges (Γ.lock .flat) y (.univ i))
    (hp : Judges (Γ.lock .flat) p ((cubes n y).fn (.univ i)))
    (hh : Judges (Γ.lock .flat) h (x.fn y)) :
    Judges Γ (comparisonTerm i n x y p h)
      (equivType (.one .flat (Display.sections x (iterated n y p) h))
        (.one .flat (Display.sections (cubes n x) p (act n x h)))) :=
  comparisonTermTyped n hx hy hp hh

example (s : Sub) : sub s (comparisonTerm i 2 x y p h) =
    comparisonTerm i 2 (sub s x) (sub s y) (sub s p) (sub s h) :=
  sub_comparison s i 2 x y p h

example : iterated 0 y p = p := rfl
example : cubes 2 y = y.power.power := rfl
example : act 2 x h = powMap x.power (powMap x h) := rfl

#print axioms RSTT.FlatParameters.Transpose.comparisonTermTyped

-- The actual universe of small types as base, with a small test.
example (n : Nat) (hx : Judges (Γ.lock .flat) x (.univ (i+1)))
    (hp : Judges (Γ.lock .flat) p ((cubes (n+1) (.univ i)).fn (.univ i)))
    (hh : Judges (Γ.lock .flat) h (x.fn (.univ i))) :
    Judges Γ (Mixed.term i n x (.univ i) p h)
      (equivType (.one .flat (Display.sections x (iterated (n+1) (.univ i) p) h))
        (.one .flat (Display.sections (cubes (n+1) x) p (act (n+1) x h)))) :=
  Mixed.termTyped n hx (.typeU i) hp hh

example (s : Sub) (n : Nat) : sub s (Mixed.term i n x (.univ i) p h) =
    Mixed.term i n (sub s x) (.univ i) (sub s p) (sub s h) :=
  Mixed.sub_term s i n x (.univ i) p h
