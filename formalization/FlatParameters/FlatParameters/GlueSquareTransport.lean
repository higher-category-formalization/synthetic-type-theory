import FlatParameters.GlueSquareBundle

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

open GlueLift (Preserves)
open TotalContraction (wkMap sub_projection projectionTyped)
open Products (pairOf pairTyped)
variable {l m n w y : Expr}

def destMotive (x a : Expr) := maps (x.wk 0) (a.wk 0) (.var 0)
def destMove (x a b w c p : Expr) :=
  FlatParameters.transport 1 (x.fn (.univ 0)) b (destMotive x a) w c p

theorem destAt (x a t : Expr) :
    Expr.subst 0 t (destMotive x a) = maps x a t := by
  rw [destMotive,← sub_replace,sub_maps]
  simp only [sub_replace,Expr.sub_wk]; rfl

theorem destMoveTyped (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hw : Judges Γ w (maps x a b)) (hc : Judges Γ c (x.fn (.univ 0)))
    (hp : Judges Γ p (.two .ident b c)) :
    Judges Γ (destMove x a b w c p) (maps x a c) := by
  have t := Judges.here (Γ:=Γ) (a:=x.fn (.univ 0))
  rw [wk_fn] at t
  have k : Judges (Γ.bind (x.fn (.univ 0))) (destMotive x a) (.univ 1) :=
    mapsTyped (hx.wk _) (ha.wkFn _) t
  rw [← destAt]
  exact (hx.fn (Judges.typeU 0)).transport hb k (by rw [destAt]; exact hw) hc hp

theorem destMoveRefl (x a b w : Expr) :
    Conv (destMove x a b w b (.one .refl b)) w := transportRefl _ _ _ _ _

def sourceMotive (x b : Expr) := maps (x.wk 0) (.var 0) (b.wk 0)
def sourceMove (x a b w c p : Expr) :=
  FlatParameters.transport 1 (x.fn (.univ 0)) a (sourceMotive x b) w c p

theorem sourceAt (x b t : Expr) :
    Expr.subst 0 t (sourceMotive x b) = maps x t b := by
  rw [sourceMotive,← sub_replace,sub_maps]
  simp only [sub_replace,Expr.sub_wk]; rfl

theorem sourceMoveTyped (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hw : Judges Γ w (maps x a b)) (hc : Judges Γ c (x.fn (.univ 0)))
    (hp : Judges Γ p (.two .ident a c)) :
    Judges Γ (sourceMove x a b w c p) (maps x c b) := by
  have t := Judges.here (Γ:=Γ) (a:=x.fn (.univ 0))
  rw [wk_fn] at t
  have k : Judges (Γ.bind (x.fn (.univ 0))) (sourceMotive x b) (.univ 1) :=
    mapsTyped (hx.wk _) t (hb.wkFn _)
  rw [← sourceAt]
  exact (hx.fn (Judges.typeU 0)).transport ha k (by rw [sourceAt]; exact hw) hc hp

theorem sourceMoveRefl (x a b w : Expr) :
    Conv (sourceMove x a b w a (.one .refl a)) w := transportRefl _ _ _ _ _

end RSTT.FlatParameters.Derivation.GlueSquares
