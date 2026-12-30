import FlatParameters.RelativeGlueApplication

/-! The total family is well-formed for any input families and fiberwise
map. No horn or locality hypotheses are needed for formation. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {Γ : Env} {x f g h i : Expr} {n : Nat}

theorem mapping (hh : Judges Γ h (Map x f g)) (hi : Judges Γ i x) :
    Judges Γ (.two .app h i) ((Expr.two .app f i).fn (.two .app g i)) := by
  have a := hh.app hi
  simp only [← sub_replace,sub_fn,Display.eval,sub] at a
  simp only [sub_replace,Expr.sub_wk] at a
  exact a

theorem productTyped (hx : Judges Γ x (.univ n)) : Judges Γ (Product x) (.univ n) :=
  by simpa only [Product,Nat.max_zero] using Products.pairTyped hx (.basic .interval)

theorem glueTyped (hx : Judges Γ x (.univ n)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g)) :
    Judges Γ (Glue x f g h) ((Product x).fn (.univ 0)) := by
  let a := Product x
  have z : Judges (Γ.bind a) (.var 0) (Product (x.wk 0)) := by
    have t := Judges.here (Γ:=Γ) (a:=Product x)
    simp only [wk_subst,sub_Product] at t
    simpa only [wk_subst] using t
  have q : Judges (Γ.bind a) eqZero (.univ 0) := .ident (.basic .interval) z.snd (.basic .lo)
  have j : Judges (Γ.bind a) (h.wk 0) (Map (x.wk 0) (f.wk 0) (g.wk 0)) := by
    simpa only [wk_subst,sub_Map,Env.bind] using hh.wk a
  have r := mapping j z.fst
  have s := (hf.wkFn a).applyFn z.fst
  have t := (hg.wkFn a).applyFn z.fst
  exact .lam (productTyped hx) (.sigma t ((q.wk _).fn
    (fiberTyped (s.wk _) (t.wk _) (r.wkFn _) .here)))

theorem innerFormed (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0))) :
    Judges Γ (Triangle.inner x f) (.univ 1) := by
  let a := Triangle.shape.fn x
  have z : Judges (Γ.bind a) (.var 0) (Triangle.shape.fn (x.wk 0)) := by
    have t := Judges.here (Γ:=Γ) (a:=Triangle.shape.fn x)
    rw [wk_fn, Expr.closed_wk _ 0 (Triangle.shapeTyped .empty).scope] at t
    exact t
  have j := (Triangle.shapeTyped _).after (hf.wkFn a) z
  have e := (Triangle.hornTestTyped _).applyFn j
  unfold Triangle.inner Triangle.allTriangles
  rw [Expr.closed_wk _ 0 (Triangle.hornTestTyped .empty).scope]
  exact .pi ((Triangle.shapeTyped _).fn hx) e

theorem testsTyped (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0))) :
    Judges Γ (Tests x f) (.univ 1) :=
  Products.pairTyped (Categories.pointSimpTyped hx hf)
    (Products.pairTyped (Categories.pointRezkTyped hx hf) (innerFormed hx hf))

end RSTT.FlatParameters.Derivation.RelativeGluing
