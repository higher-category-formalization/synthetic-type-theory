import FlatParameters.Diagram38Forward

/-! Extract transport from a cylinder by restricting the chosen lifts to its vertical lines. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
open RelativeGluing (Product sub_Product)
open Triangle (I)
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 1300

def direct (x z : Expr) := Expr.bind .lam I (.pack (Product (x.wk 0)) (z.wk 0) (.var 0))
def line (x d z : Expr) := after I d (direct x z)

theorem sub_direct (s : Sub) (x z : Expr) :
    sub s (direct x z) = direct (sub s x) (sub s z) := by
  simp only [direct,sub,sub_Product,sub_wk]; rfl
theorem sub_line (s : Sub) (x d z : Expr) :
    sub s (line x d z) = line (sub s x) (sub s d) (sub s z) := by
  rw [line,sub_after,sub_direct]; rfl
theorem directBeta (x z t : Expr) :
    Conv (.two .app (direct x z) t) (.pack (Product x) z t) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub,sub_Product,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _
theorem lineBeta (x d z t : Expr) :
    Conv (.two .app (line x d z) t) (.two .app d (.pack (Product x) z t)) :=
  .trans (afterBeta _ _ _ _) (.two (.refl _) (directBeta _ _ _))

variable {Γ : Env} {x d z : Expr}
theorem directTyped (hx : Judges Γ x (.univ 1)) (hz : Judges Γ z x) :
    Judges Γ (direct x z) (Product x).power := by
  rw [Expr.power,Expr.fn,wk_subst (Product x),sub_Product,← wk_subst]
  exact .lam (.basic .interval) (Cocart.putTyped (hx.wk _) (.basic .interval) (hz.wk _) .here)
theorem lineTyped (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x))
    (hz : Judges Γ z x) : Judges Γ (line x d z) TT.cat.power :=
  (Judges.basic .interval).after hd (directTyped hx hz)

namespace Extract
def side (x a z t : Expr) := Expr.two .app a (.two .app (direct x z) t)
def choose (x w z : Expr) := Expr.two .app w (direct x z)
def value (a k : Expr) := Expr.bind .lam a
  (.two .app (.one .fst (.two .app (k.wk 0) (.var 0))) (.basic .hi))
def projection (x a w z : Expr) :=
  let u := side x a z (.basic .lo)
  let v := side x a z (.basic .hi)
  record u v (value u (choose x w z))

theorem sub_value (s : Sub) (a k : Expr) :
    sub s (value a k) = value (sub s a) (sub s k) := by
  simp only [value,sub,sub_wk]; rfl
theorem sub_projection (s : Sub) (x a w z : Expr) :
    sub s (projection x a w z) = projection (sub s x) (sub s a) (sub s w) (sub s z) := by
  simp only [projection,sub_record,sub_value,choose,side,sub,sub_direct]

theorem raw : Conv (.two .app (decode (.var 3) (.var 2) (.var 1)) (.var 0))
    (projection (.var 3) (.var 2) (.var 1) (.var 0)) :=
  ((conversion _ _ 50).get (by decide +kernel)).down

theorem compute (x a w z : Expr) :
    Conv (.two .app (decode x a w) z) (projection x a w z) := by
  have h := raw.subst (MarkedRows.fourArgs x a w z)
  rw [sub,sub_decode,sub_projection] at h
  exact h
end Extract
end RSTT.FlatParameters.Derivation.Edge38
