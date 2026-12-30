import FlatParameters.GlueSquareApply

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

open TotalContraction (reverseTest sub_reverseTest)
open GlueLift (applyGraph arrows atBase atSource atTarget atMap)

def commutes (x a f g h k : Expr) := Expr.bind .pi x
  (cond (Display.eval a) (Display.eval f) (Display.eval g) (Display.eval h) (Display.eval k))
theorem sub_commutes (s : Sub) (x a f g h k : Expr) :
    sub s (commutes x a f g h k) =
    commutes (sub s x) (sub s a) (sub s f) (sub s g) (sub s h) (sub s k) := by
  simp only [commutes,sub,sub_cond,Display.eval,sub_wk]; rfl

theorem pointwise (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hh : Judges Γ h (Map x a c)) (hu : Judges Γ u (onTotal x a c h)) :
    ∃ t, Judges Γ t (.bind .pi x (testAt a c h)) := by
  have t : Judges Γ (TotalReflection.op 1)
      (arrows 1 (reverseTest (.var 3) (.var 2) (.var 1) (.var 0))) :=
    TotalReflection.largeTyped Γ
  have k := applyGraph t hx ha hc hh
  rw [sub_reverseTest,sub,sub,sub,sub,atBase,GlueLift.atSource,atTarget,GlueLift.atMap] at k
  exact ⟨_,k.applyFn hu⟩

theorem each (hz : Judges Γ z x) (hu : Judges Γ u (.bind .pi x (testAt a c h))) :
    Judges Γ (.two .app u z) (eachAt a c h z) := by
  have m := hu.app hz
  rw [← sub_replace] at m
  simp only [testAt,eachAt,sub_invertible,sub] at m
  simp only [sub_replace,Expr.sub_wk] at m
  exact m

theorem atFamily (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hd : Judges Γ d (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x c d))
    (hh : Judges Γ h (Map x a c)) (hk : Judges Γ k (Map x b d))
    (hu : Judges Γ u (onTotal x a c h)) (hv : Judges Γ v (onTotal x b d k))
    (hp : Judges Γ p (commutes x a f g h k)) (hz : Judges Γ z x) :
    ∃ l, Judges Γ l (.two .ident (.two .app (R x a b f) z) (.two .app (R x c d g) z)) := by
  obtain ⟨_,i⟩ := pointwise hx ha hc hh hu
  obtain ⟨_,j⟩ := pointwise hx hb hd hk hv
  have e := hp.app hz
  rw [← sub_replace,sub_cond] at e
  simp only [sub_replace,Display.evalBeta] at e
  obtain ⟨_,l⟩ := atPoint (ha.applyFn hz) (hb.applyFn hz) (hc.applyFn hz) (hd.applyFn hz)
    (mapping hf hz) (mapping hg hz) (mapping hh hz) (mapping hk hz) (each hz i) (each hz j) e
  have m := RTyped hx ha hb hf
  have n := RTyped hx hc hd hg
  exact ⟨_,l.conv (.ident (Diagram38.arrowTypeTyped _) (m.applyFn hz) (n.applyFn hz))
    (.two (Diagram38.RBeta _ _ _ _ _).symm (Diagram38.RBeta _ _ _ _ _).symm)⟩

end RSTT.FlatParameters.Derivation.GlueSquares
