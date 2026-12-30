import FlatParameters.Diagram38Projection
import FlatParameters.Diagram38Fibers

/-! The action of the constant diagram functor on endpoint pairs. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Projection
open TT LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5800000
variable {Γ : Env} {a b c f g h p q : Expr} {i j k : Nat}

open Interval (X xTyped)

def endpoints := Products.pairOf TT.cat TT.cat
def pair (a b : Expr) := Expr.pack endpoints a b
def eval := Expr.bind .lam TT.cat.power
  (pair (.two .app (.var 0) (.basic .lo)) (.two .app (.var 0) (.basic .hi)))
def fixed (a : Expr) := Expr.two .app (Interval.constant TT.cat) a
def pairConst := Expr.bind .lam endpoints
  (Fibers.pair X (fixed (.one .fst (.var 0))) (fixed (.one .snd (.var 0))))

theorem endpointsTyped (Γ : Env) : Judges Γ endpoints (.univ 1) :=
  Products.pairTyped (Categories.categoryTyped Γ) (Categories.categoryTyped Γ)
theorem pairTyped (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    Judges Γ (pair a b) endpoints :=
  Cocart.putTyped (Categories.categoryTyped Γ) (Categories.categoryTyped Γ) ha hb
theorem evalTyped (Γ : Env) : Judges Γ eval (TT.cat.power.fn endpoints) := by
  have z := Judges.here (Γ:=Γ) (a:=Interval.I.fn TT.cat)
  rw [wk_fn,Expr.constant_wk TT.cat_typed.scope] at z
  rw [Expr.fn,Expr.closed_wk _ 0 (endpointsTyped .empty).scope]
  exact .lam (powerTyped Γ) (pairTyped (z.applyFn (.basic .lo)) (z.applyFn (.basic .hi)))
theorem fixedTyped (ha : Judges Γ a TT.cat) : Judges Γ (fixed a) (X.fn TT.cat) :=
  (Interval.constantTyped (Categories.categoryTyped Γ)).applyFn ha
theorem pairConstTyped (Γ : Env) : Judges Γ pairConst (endpoints.fn (Fibers.ends X)) := by
  have z := Judges.here (Γ:=Γ) (a:=endpoints)
  rw [Expr.closed_wk endpoints 0 (endpointsTyped .empty).scope] at z
  rw [Expr.fn,Expr.closed_wk _ 0 (Fibers.endsTyped (xTyped .empty)).scope]
  exact .lam (endpointsTyped Γ) (Fibers.pairTyped (xTyped _) (fixedTyped z.fst)
    (fixedTyped (Categories.tailTyped z)))

theorem evalBeta (d : Expr) : Conv (.two .app eval d)
    (pair (.two .app d (.basic .lo)) (.two .app d (.basic .hi))) := by
  apply Conv.trans .beta
  rw [← sub_replace,pair,sub,constSub _ (endpointsTyped .empty)]
  exact .refl _
theorem pairConstBeta (a b : Expr) :
    Conv (.two .app pairConst (pair a b)) (Fibers.pair X (fixed a) (fixed b)) :=
  by
    apply Conv.trans .beta
    rw [← sub_replace,Fibers.sub_pair]
    simp only [fixed,sub,Interval.sub_constant,constSub _ (Categories.categoryTyped .empty)]
    exact .pack (.refl _) (.two (.refl _) .fst) (.two (.refl _) .snd)

def pointwise (x y f : Expr) := Expr.bind .lam (Products.pairOf x x)
  (.pack (Products.pairOf (y.wk 0) (y.wk 0))
    (.two .app (f.wk 0) (.one .fst (.var 0))) (.two .app (f.wk 0) (.one .snd (.var 0))))

theorem sub_pointwise (s : Sub) (x y f : Expr) :
    sub s (pointwise x y f) = pointwise (sub s x) (sub s y) (sub s f) := by
  simp only [pointwise,sub,Products.sub_pairOf,sub_wk]; rfl

theorem generic :
    Conv (.one .fst (Products.product 1 (.var 2) (.var 2) (.var 1) (.var 1) (.var 0) (.var 0)))
      (pointwise (.var 2) (.var 1) (.one .fst (.var 0))) := by
  apply Conv.trans (.one (.two (.two (.two (.two (.two (.two .beta
    (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)))
  apply Conv.trans (.one (.two (.two (.two (.two (.two .beta
    (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)))
  apply Conv.trans (.one (.two (.two (.two (.two .beta
    (.refl _)) (.refl _)) (.refl _)) (.refl _)))
  apply Conv.trans (.one (.two (.two (.two .beta (.refl _)) (.refl _)) (.refl _)))
  apply Conv.trans (.one (.two (.two .beta (.refl _)) (.refl _)))
  apply Conv.trans (.one (.two .beta (.refl _)))
  apply Conv.trans (.one .beta)
  apply Conv.trans .fst
  exact .refl _

theorem productAction (p : Expr) :
    Conv (.one .fst (Products.product 1 TT.cat TT.cat (X.fn TT.cat) (X.fn TT.cat)
      (.pack (equivType TT.cat (X.fn TT.cat)) (Interval.constant TT.cat) p)
      (.pack (equivType TT.cat (X.fn TT.cat)) (Interval.constant TT.cat) p))) pairConst := by
  let e := Expr.pack (equivType TT.cat (X.fn TT.cat)) (Interval.constant TT.cat) p
  let s := Transpose.add (atInputs TT.cat (X.fn TT.cat)) e
  have t := generic.subst s
  rw [sub_pointwise,Products.product] at t
  simp only [evaluate,sub,constSub _ (productAt .empty 1)] at t
  refine Conv.trans t ?_
  change Conv (pointwise TT.cat (X.fn TT.cat) (.one .fst e)) pairConst
  rw [pointwise,Expr.closed_wk _ 0 ((xTyped .empty).fn (Categories.categoryTyped .empty)).scope]
  have u := convWk (Conv.fst (a:=equivType TT.cat (X.fn TT.cat)) (x:=Interval.constant TT.cat) (y:=p))
  rw [Expr.closed_wk _ 0 (Interval.constantTyped (Categories.categoryTyped .empty)).scope] at u
  exact .bind (.refl _) (.pack (.refl _) (.two u (.refl _)) (.two u (.refl _)))

theorem pairConstEquiv (Γ : Env) :
    ∃ t, Judges Γ t (invertible endpoints (Fibers.ends X) pairConst) := by
  have a := Categories.categoryTyped Γ
  have b := Interval.mapsTyped a
  have e := packEquiv a b (Interval.constantTyped a) (Interval.constantEquiv a)
  have t := equivProof (Products.productTyped a a b b e e)
  exact ⟨_,t.conv (invertibleTyped (endpointsTyped Γ) (Fibers.endsTyped (xTyped Γ))
    (pairConstTyped Γ)) (GluingHorn.mapCongr (.refl _) (.refl _) (productAction _))⟩

end RSTT.FlatParameters.Derivation.Diagram38.Projection
