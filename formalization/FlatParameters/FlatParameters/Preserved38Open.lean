import FlatParameters.Preserved38Interval

/-! Open application of the preservation argument. The dependent
arguments are kept symbolic, including both endpoint witnesses and
the prescribed map of lines. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
open HomEndpoints (separate sub_separate)
open Glue36.Applied (subPreserves)

theorem rawTyped : Judges .empty (Fiber38.rawMap 0) (Fiber38.rawType 0) :=
  Fiber38.mapChecked.closed 0 .empty
theorem sub_image (s : Sub) (t d m a b : Expr) :
    sub s (image t d m a b) = image (sub s t) (sub s d) (sub s m) (sub s a) (sub s b) := by
  simp only [image,evaluate,I,lo,hi,sub,constSub _ rawTyped]
theorem sub_side (s : Sub) (q j : Expr) : sub s (side q j) = side (sub s q) (sub s j) := by
  simp only [side,I,Display.eval,sub,sub_wk]; rfl
theorem sub_line (s : Sub) (q m : Expr) :
    sub s (line q m) = line (sub s q) (sub s m) := by
  simp only [line,I,Display.eval,sub,sub_wk]; rfl
theorem sub_keeps (s : Sub) (d m q : Expr) :
    sub s (keeps d m q) = keeps (sub s d) (sub s m) (sub s q) := by
  simp only [keeps,subPreserves,sub_after,source,target,sub_line,sub_side,I,lo,hi,sub]
theorem sub_claim (s : Sub) (t d m a b q : Expr) :
    sub s (claim t d m a b q) =
      claim (sub s t) (sub s d) (sub s m) (sub s a) (sub s b) (sub s q) := by
  simp only [claim,sub_fn,sub_keeps,result,sub,sub_image,lo,hi]
theorem sub_curve (s : Sub) (t d m a b : Expr) :
    sub s (curve t d m a b) = curve (sub s t) (sub s d) (sub s m) (sub s a) (sub s b) := by
  simp only [curve,Expr.power,sub_fn,sub,sub_separate,sub_claim,sub_wk]; rfl
theorem sub_last (s : Sub) (t d m a : Expr) :
    sub s (last t d m a) = last (sub s t) (sub s d) (sub s m) (sub s a) := by
  simp only [last,sub,sub_curve,sub_wk]; rfl
theorem sub_both (s : Sub) (t d m : Expr) :
    sub s (both t d m) = both (sub s t) (sub s d) (sub s m) := by
  simp only [both,sub,sub_last,sub_wk]; rfl
theorem sub_acts (s : Sub) (t d : Expr) : sub s (acts t d) = acts (sub s t) (sub s d) := by
  simp only [acts,Expr.power,sub,sub_fn,sub_wk]; rfl
theorem sub_action (s : Sub) (t d : Expr) : sub s (action t d) = action (sub s t) (sub s d) := by
  simp only [action,sub,sub_acts,sub_both,sub_wk]; rfl
theorem sub_premise (s : Sub) (t d : Expr) :
    sub s (premise t d) = premise (sub s t) (sub s d) := by
  simp only [premise,sub_fn,sub_action,Categories.pointRezk,Categories.coherent,
    Transpose.tested,Display.sub_sections,Transpose.sub_cubes,Transpose.sub_act,
    constSub s (Realization.codeTyped .empty),
    constSub s (Categories.rezkTyped .empty),constSub s (Categories.liftsTyped .empty)]
theorem sub_decoder (s : Sub) (t : Expr) : sub s (decoder t) = decoder (sub s t) := by
  simp only [decoder,sub_fn,sub,sub_premise,sub_wk]; rfl

variable {Γ : Env} {t d m a b q k h : Expr}

theorem opened (ht : Judges Γ t (.univ 1)) (hd : Judges Γ d (t.fn (.univ 0))) :
    Judges Γ (evaluate intervalOp t d) (premise t d) := by
  have v := (intervalTyped Γ).app ht
  rw [← sub_replace,sub_decoder] at v
  change Judges Γ _ (decoder t) at v
  have u := v.app hd
  rw [← sub_replace,sub_premise,sub_replace,Expr.sub_wk] at u
  exact u

def operate (h m a b q k : Expr) := Expr.two .app (evaluate (evaluate h m a) b q) k
theorem applyAction (hh : Judges Γ h (action t d)) (hm : Judges Γ m (acts t d))
    (ha : Judges Γ a t) (hb : Judges Γ b t) (hq : Judges Γ q (separate t a b).power)
    (hk : Judges Γ k (keeps d m q)) :
    Judges Γ (operate h m a b q k) (result t d m a b q) := by
  have u := hh.app hm
  rw [← sub_replace,sub_both] at u
  simp only [sub_replace,Expr.sub_wk] at u
  change Judges Γ _ (both t d m) at u
  have v := u.app ha
  rw [← sub_replace,sub_last] at v
  simp only [sub_replace,Expr.sub_wk] at v
  change Judges Γ _ (last t d m a) at v
  have w := v.app hb
  rw [← sub_replace,sub_curve] at w
  simp only [sub_replace,Expr.sub_wk] at w
  change Judges Γ _ (curve t d m a b) at w
  have y := w.app hq
  rw [← sub_replace,sub_claim] at y
  simp only [sub_replace,Expr.sub_wk] at y
  exact y.applyFn hk

end RSTT.FlatParameters.Derivation.Preserved38
