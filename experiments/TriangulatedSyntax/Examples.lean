import TriangulatedSyntax

open RSTT.TT RSTT.TT.Form

example {a b i j} (h : Has [] a (.univ i)) (k : Has [] b (.univ j)) :
    Has [dst a b] (counitPath (.two .tiny a b) (.var 0))
      (.two .ident (.two .app (forward a b) (inverseTerm (.two .tiny a b) (.var 0))) (.var 0)) :=
  rightTriangle h k

example {x p i j} (hx : Has [] x (.univ i)) (hp : Has [x.power] p (.univ j)) :
    Has [x] (transpose x p) (.univ (max i j)) := transpose_typed hx hp

example : Has [] (spaces 0) (.univ 1) := spaces_typed
example : Has [] cat (.univ 1) := cat_typed
example : Has [] (program cat projection) (signature cat (Expr.fn groth (.var 1))) := projectCat

example : (check (derive 30) [] (binary .tiny I I 0) (ax8 I I 0)).isSome := rfl
example : (check (derive 30) [] (binary .tiny I I 0) (ax8 I (U 0) 0)).isSome = false := rfl
example {a} : ¬ Has [.univ 0] (.one .repr (.var 0)) a := no_unrestricted
example : (derive 30 [.univ 0] (.two .tiny (.var 0) (.basic .unit))).isSome = false := rfl
example : (derive 30 [.univ 0] (.one .eps (.var 0))).isSome = false := rfl
example : (derive 30 [.univ 0] (.one .introFlat (.var 0))).isSome = false := rfl
example : (derive 30 [.univ 0] (.one .out (.var 0))).isSome = false := rfl
