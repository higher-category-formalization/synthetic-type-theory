import FlatParameters.CocartRepack

namespace RSTT.FlatParameters.Cocart
open TT Products Derivation.Promotion.DiagramTest
set_option maxRecDepth 42000
set_option maxHeartbeats 7500000
variable {Γ : Env} {a b p q e x h : Expr}

def geometry (x h : Expr) := pairOf (Triangle.inner x h) (globalLifts x h)
def dataOf (x h : Expr) := pairOf (Categories.pointRezk x h) (geometry x h)
def conditions (x h : Expr) := pairOf (Categories.pointSimp x h) (dataOf x h)
def exchange (x h : Expr) := Expr.bind .lam (Categories.pointRezk x h)
  (.bind .lam ((Triangle.inner x h).wk 0)
    (atFamily ((x.wk 0).wk 0) ((h.wk 0).wk 0) (.var 1) (.var 0)))
def transfer (x h : Expr) := repack (Categories.pointRezk x h) (Triangle.inner x h)
  (Categories.coherent x h) (globalLifts x h) (exchange x h)
def upgrade (x h : Expr) :=
  let s := Categories.pointSimp x h
  product 1 s (Triangle.dataOf x h) s (dataOf x h) (Equiv.identity 1 s) (transfer x h)

theorem subInner (s : Sub) (x h : Expr) :
    sub s (Triangle.inner x h) = Triangle.inner (sub s x) (sub s h) := by
  simp only [Triangle.inner,Triangle.sub_allTriangles, constSub s (Triangle.hornTestTyped .empty)]
theorem subR (s : Sub) (x h : Expr) :
    sub s (Categories.pointRezk x h) = Categories.pointRezk (sub s x) (sub s h) := by
  simp only [Categories.pointRezk,Display.sub_sections,constSub s (Categories.rezkTyped .empty)]
theorem wkR (x h : Expr) :
    (Categories.pointRezk x h).wk 0 = Categories.pointRezk (x.wk 0) (h.wk 0) := by
  simp only [wk_subst,subR]
theorem wkI (x h : Expr) :
    (Triangle.inner x h).wk 0 = Triangle.inner (x.wk 0) (h.wk 0) := by
  simp only [wk_subst,subInner]
theorem wkComparison (x h : Expr) :
    (equivType (Categories.coherent x h) (globalLifts x h)).wk 0 =
    equivType (Categories.coherent (x.wk 0) (h.wk 0)) (globalLifts (x.wk 0) (h.wk 0)) := by
  simp only [wk_subst,sub_equivType,subLocal,subGlobal]
section
variable (hx : Judges Γ x U) (hh : Judges Γ h (x.fn (.univ 0)))
include hx hh
theorem dataTyped : Judges Γ (dataOf x h) U :=
  sameTyped (Categories.pointRezkTyped hx hh) (sameTyped (Triangle.innerTyped hx hh) (globalLiftsTyped hx hh))
theorem conditionsTyped : Judges Γ (conditions x h) U :=
  sameTyped (Categories.pointSimpTyped hx hh) (dataTyped hx hh)

theorem exchangeTyped :
    Judges Γ (exchange x h) ((Categories.pointRezk x h).fn ((Triangle.inner x h).fn
      (equivType (Categories.coherent x h) (globalLifts x h)))) := by
  let r := Categories.pointRezk x h
  let v := (Triangle.inner x h).wk 0
  have kr := (Judges.here (Γ:=Γ) (a:=r)).wk v
  have kv := Judges.here (Γ:=Γ.bind r) (a:=v)
  change Judges _ _ (((Categories.pointRezk x h).wk 0).wk 0) at kr
  change Judges _ _ (((Triangle.inner x h).wk 0).wk 0) at kv
  rw [wkR,wkR] at kr
  rw [wkI,wkI] at kv
  have t := specialize ((hx.wk r).wk v) ((hh.wkFn r).wkFn v) kr kv
  refine Judges.lam (Categories.pointRezkTyped hx hh) ?_
  rw [wk_fn]
  refine Judges.lam ((Triangle.innerTyped hx hh).wk r) ?_
  rw [wkComparison,wkComparison]
  exact t

theorem transferTyped : Judges Γ (transfer x h) (equivType (Triangle.dataOf x h) (dataOf x h)) :=
  repackTyped (Categories.pointRezkTyped hx hh) (Triangle.innerTyped hx hh)
    (Categories.coherentTyped hx hh) (globalLiftsTyped hx hh) (exchangeTyped hx hh)
theorem upgradeTyped : Judges Γ (upgrade x h)
    (equivType (Triangle.conditions x h) (conditions x h)) := by
  have s := Categories.pointSimpTyped hx hh
  exact productTyped s (Triangle.dataTyped hx hh) s (dataTyped hx hh)
    (Equiv.identityTyped s) (transferTyped hx hh)
end

end RSTT.FlatParameters.Cocart
