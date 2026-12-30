import FlatParameters.GlueSquareFamily

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

open TotalContraction (wkMap sub_projection)

theorem wkTotal (hu : Judges Γ u (onTotal x a c h)) (y : Expr) :
    Judges (Γ.bind y) (u.wk 0) (onTotal (x.wk 0) (a.wk 0) (c.wk 0) (h.wk 0)) := by
  simpa only [Env.bind,wk_subst,onTotal,sub_invertible,Display.sub_total,sub_projection] using hu.wk y
theorem wkCommutes (hp : Judges Γ p (commutes x a f g h k)) (y : Expr) :
    Judges (Γ.bind y) (p.wk 0) (commutes (x.wk 0) (a.wk 0) (f.wk 0) (g.wk 0) (h.wk 0) (k.wk 0)) := by
  simpa only [Env.bind,wk_subst,sub_commutes] using hp.wk y

theorem arrows (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hd : Judges Γ d (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x c d))
    (hh : Judges Γ h (Map x a c)) (hk : Judges Γ k (Map x b d))
    (hu : Judges Γ u (onTotal x a c h)) (hv : Judges Γ v (onTotal x b d k))
    (hp : Judges Γ p (commutes x a f g h k)) :
    ∃ l, Judges Γ l (.two .ident (R x a b f) (R x c d g)) := by
  obtain ⟨_,t⟩ := atFamily (hx.wk x) (ha.wkFn x) (hb.wkFn x) (hc.wkFn x) (hd.wkFn x)
    (wkMap hf x) (wkMap hg x) (wkMap hh x) (wkMap hk x) (wkTotal hu x) (wkTotal hv x)
    (wkCommutes hp x) .here
  have l := RTyped hx ha hb hf
  have r := RTyped hx hc hd hg
  have w (i j k : Expr) : (R x i j k).wk 0 = R (x.wk 0) (i.wk 0) (j.wk 0) (k.wk 0) := by
    simp only [wk_subst,Diagram38.sub_R]
  rw [← w a b f,← w c d g] at t
  exact ⟨_,Ext.bodyTyped hx ((Diagram38.arrowTypeTyped Γ).wk x) l r (.lam hx t)⟩

end RSTT.FlatParameters.Derivation.GlueSquares
