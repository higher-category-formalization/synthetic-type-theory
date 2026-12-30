import FlatParameters.FiberComparison.ImageLaws

/-! An equivalence induces equivalences on identity types, without
requiring the source and target to inhabit the same universe. -/
namespace RSTT.FlatParameters.Image
open TT
variable {Γ : Env} {a b f x y p : Expr} {i j : Nat}

def left (i j : Nat) (a f p x y : Expr) :=
  Expr.bind .lam (.two .ident x y)
    (first i j (a.wk 0) (f.wk 0) (p.wk 0) (x.wk 0) (y.wk 0) (.var 0))

def right (i j : Nat) (a f p x y : Expr) :=
  Expr.bind .lam (.two .ident (.two .app f x) (.two .app f y))
    (second i j (a.wk 0) (f.wk 0) (p.wk 0) (x.wk 0) (y.wk 0) (.var 0))

def onPaths (i j : Nat) (a f p x y : Expr) :=
  let u := Expr.two .ident x y
  let v := Expr.two .ident (.two .app f x) (.two .app f y)
  Expr.pack (equivType u v) (imagePath j a f x y)
    (QuasiInverse.isEquiv i j u v (imagePath j a f x y) (inversePath i j a f p x y)
      (left i j a f p x y) (right i j a f p x y))

theorem wk_imagePath (j : Nat) (a f x y : Expr) :
    (imagePath j a f x y).wk 0 = imagePath j (a.wk 0) (f.wk 0) (x.wk 0) (y.wk 0) := by
  simp only [wk_subst, sub_imagePath]

theorem wk_inversePath (i j : Nat) (a f p x y : Expr) :
    (inversePath i j a f p x y).wk 0 =
      inversePath i j (a.wk 0) (f.wk 0) (p.wk 0) (x.wk 0) (y.wk 0) := by
  simp only [wk_subst, sub_inversePath]

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hf : Judges Γ f (a.fn b))
    (hp : Judges Γ p (invertible a b f)) (hx : Judges Γ x a) (hy : Judges Γ y a)
include ha hb hf hp hx hy

theorem leftTyped : Judges Γ (left i j a f p x y)
    (homotopyId (.two .ident x y) (inversePath i j a f p x y) (imagePath j a f x y)) := by
  let d := Expr.two .ident x y
  rw [homotopyId, wk_inversePath, wk_imagePath]
  exact .lam (.ident ha hx hy) (firstTyped (ha.wk d) (hb.wk d) (hf.wkFn d)
    (wkInvertible hp d) (hx.wk d) (hy.wk d) (Judges.here (a:=d)))

theorem rightTyped : Judges Γ (right i j a f p x y)
    (homotopyId (.two .ident (.two .app f x) (.two .app f y))
      (imagePath j a f x y) (inversePath i j a f p x y)) := by
  let d := Expr.two .ident (.two .app f x) (.two .app f y)
  rw [homotopyId, wk_inversePath, wk_imagePath]
  exact .lam (.ident hb (hf.applyFn hx) (hf.applyFn hy))
    (secondTyped (ha.wk d) (hb.wk d) (hf.wkFn d) (wkInvertible hp d)
      (hx.wk d) (hy.wk d) (Judges.here (a:=d)))

theorem onPathsTyped : Judges Γ (onPaths i j a f p x y)
    (equivType (.two .ident x y) (.two .ident (.two .app f x) (.two .app f y))) := by
  have u := Judges.ident ha hx hy
  have v := Judges.ident hb (hf.applyFn hx) (hf.applyFn hy)
  have m := mapTyped ha hb hf hx hy
  exact packEquiv u v m (QuasiInverse.isEquivTyped u v m (inverseTyped ha hb hf hp hx hy)
    (leftTyped ha hb hf hp hx hy) (rightTyped ha hb hf hp hx hy))

end
end RSTT.FlatParameters.Image
