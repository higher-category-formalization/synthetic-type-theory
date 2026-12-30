import FlatParameters.LevelShift
import FlatParameters.Reduce

open RSTT.TT RSTT.FlatParameters
variable {Γ : Env} {f x a b : Expr} {i : Nat}

example (hf : Judges Γ f (a.fn b)) (hx : Judges Γ x a) (hb : Judges Γ b (.univ i)) :
    Judges Γ (.one .refl (.one .refl (.two .app f x)))
      (.two .ident (.two .ap f (.one .refl x)) (.one .refl (.two .app f x))) := by
  have v := hf.applyFn hx
  have e := Judges.ap hf hx hx (.refl hx)
  exact (Judges.refl (Judges.refl v)).conv
    (.ident (.ident hb v v) e (.refl v)) (.two Conv.apRefl.symm (.refl _))

example (r : Sub) :
    Conv (sub r (.two .ap f (.one .refl x))) (sub r (.one .refl (.two .app f x))) :=
  Conv.apRefl.subst r

example : (Derivation.conversion (.two .ap (.var 1) (.one .refl (.var 0)))
    (.one .refl (.two .app (.var 1) (.var 0))) 8).isSome := by decide +kernel

example : (Derivation.conversion (.two .ap (.var 1) (.var 2))
    (.one .refl (.two .app (.var 1) (.var 0))) 8).isSome = false := by decide +kernel
