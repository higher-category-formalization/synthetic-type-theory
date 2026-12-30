import FlatParameters.DisplayEquiv

/-! Specialization at the power map. The final application computes
pointwise as P(h ∘ t) under the fresh interval-power binder. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b c d p x y h : Expr} {i j k : Nat}

theorem equivCongr (e : Conv a b) (v : Conv c d) : Conv (equivType a c) (equivType b d) := by
  have t := convFeed e v (equivType (.var 1) (.var 0))
  simp only [sub_equivType, sub, feed0, feed1] at t
  exact t

namespace Display

def indexed (x a p h : Expr) := Expr.bind .pi x
  (fiber ((total a p).wk 0) ((fst a p).wk 0) (.two .app (h.wk 0) (.var 0)))

theorem wk_fst (a p : Expr) :
    (fst a p).wk 0 = fst (a.wk 0) (p.wk 0) := by simp only [wk_subst, sub_fst]

theorem indexed_eq (x a p h : Expr) : indexed x a p h = lifts x a p h := by
  rw [indexed, wk_total, wk_fst]; rfl

theorem indexedTyped (hx : Judges Γ x (.univ k)) (ha : Judges Γ a (.univ i))
    (hp : Judges Γ p (a.fn (.univ j))) (hh : Judges Γ h (x.fn a)) :
    Judges Γ (indexed x a p h) (.univ (max k (max i j))) := by
  rw [indexed_eq]
  exact liftsTyped hx ha hp hh

theorem indexedComparison (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (.univ i))
    (hp : Judges Γ p (a.fn (.univ i))) (hh : Judges Γ h (x.fn a)) :
    Judges Γ (comparison i x a p h) (equivType (indexed x a p h) (sections x p h)) := by
  rw [indexed_eq]
  exact comparisonTyped hx ha hp hh

def powered (x p h : Expr) :=
  Expr.bind .pi x.power (.two .app (p.wk 0) (after (.basic .interval) (h.wk 0) (.var 0)))

theorem poweredTyped (hx : Judges Γ x (.univ k))
    (hp : Judges Γ p (y.power.fn (.univ j))) (hh : Judges Γ h (x.fn y)) :
    Judges Γ (powered x p h) (.univ (max k j)) := by
  let w := x.power
  have t := hp.wkFn w
  rw [wk_power] at t
  have v := Judges.here (Γ:=Γ) (a:=x.power)
  rw [wk_power] at v
  exact .pi hx.power (t.applyFn ((Judges.basic .interval).after (hh.wkFn w) v))

theorem poweredComparison (hx : Judges Γ x (.univ i)) (hy : Judges Γ y (.univ i))
    (hp : Judges Γ p (y.power.fn (.univ i))) (hh : Judges Γ h (x.fn y)) :
    Judges Γ (comparison i x.power y.power p (powMap x h))
      (equivType (indexed x.power y.power p (powMap x h)) (powered x p h)) := by
  have k := indexedComparison hx.power hy.power hp (powerAction hx hh)
  have u := indexedTyped hx.power hy.power hp (powerAction hx hh)
  have v := poweredTyped hx hp hh
  refine k.conv (equivTyped u v) (equivCongr (.refl _) (.bind (.refl _) (.two (.refl _) ?_)))
  rw [eval, wk_powMap]
  exact powBeta _ _ _

end Display
end RSTT.FlatParameters
