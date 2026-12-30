import FlatParameters.RecordSections

/-! Combine two comparisons without collapsing either witness type. -/
namespace RSTT.FlatParameters.Products
open TT LICS.Mode
variable {Γ : Env} {a b p q e f x y h : Expr} {i j : Nat}

def compareRecord (i j : Nat) (x y p q h a b e f : Expr) :=
  let l := Expr.one .flat (Display.sections x p h)
  let r := Expr.one .flat (Display.sections x q h)
  let s := Expr.one .flat (Display.sections x (record y p q) h)
  let u := Expr.one .flat a
  let v := Expr.one .flat b
  let t := Expr.one .flat (pairOf a b)
  Equiv.compose i i s (pairOf l r) t (separate i j x y p q h)
    (Equiv.compose i i (pairOf l r) (pairOf u v) t
      (product i l r u v e f) (Equiv.symm i i t (pairOf u v) (splitFlat i a b)))

theorem compareRecordTyped (le : i = j ∨ i = j+1)
    (hx : Judges (Γ.lock flat) x (.univ i)) (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p (y.fn (.univ j))) (hq : Judges (Γ.lock flat) q (y.fn (.univ i)))
    (hh : Judges (Γ.lock flat) h (x.fn y))
    (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ i))
    (he : Judges Γ e (equivType (.one .flat (Display.sections x p h)) (.one .flat a)))
    (hf : Judges Γ f (equivType (.one .flat (Display.sections x q h)) (.one .flat b))) :
    Judges Γ (compareRecord i j x y p q h a b e f)
      (equivType (.one .flat (Display.sections x (record y p q) h)) (.one .flat (pairOf a b))) := by
  have l := Judges.flat (sectionsTyped le hx hp hh)
  have r := Judges.flat (sectionsTyped (.inl rfl) hx hq hh)
  have s := Judges.flat (sectionsTyped (.inl rfl) hx (recordTyped le hy hp hq) hh)
  have t := Judges.flat (sameTyped ha hb)
  have d := sameTyped (.flat ha) (.flat hb)
  have u := productTyped l r (.flat ha) (.flat hb) he hf
  exact Equiv.composeTyped s (sameTyped l r) t (separateTyped le hx hy hp hq hh)
    (Equiv.composeTyped (sameTyped l r) d t u (Equiv.symmTyped t d (splitFlatTyped ha hb)))

end RSTT.FlatParameters.Products
