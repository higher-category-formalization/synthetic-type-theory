import FlatParameters.CocartClassify

namespace RSTT.FlatParameters.Cocart
open TT Products Transpose LICS.Mode
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000
variable {Γ : Env} {a b e x y z p h f u : Expr} {i j k : Nat}

def restrict (n : Nat) (x f u : Expr) :=
  let a := cubes n x
  after a u (act n x f)
theorem congrAct {g : Expr} (n : Nat) (x : Expr) (e : Conv f g) :
    Conv (act n x f) (act n x g) := by
  induction n generalizing x f g with
  | zero => exact e
  | succ n ih =>
    apply ih
    exact .bind (.refl _) (.bind (.refl _) (.two (convWk (convWk e)) (.refl _)))
theorem actAfter (n : Nat) (x y h f : Expr) :
    Conv (act n x (after x h f)) (after (cubes n x) (act n y h) (act n x f)) := by
  induction n generalizing x y h f with
  | zero => exact .refl _
  | succ n ih =>
    exact (congrAct n x.power (powAfter x y h f)).trans
      (ih x.power y.power (powMap y h) (powMap x f))

theorem pullSections (hx : Judges Γ x (.univ i)) (hf : Judges Γ f (x.fn y))
    (hg : Judges Γ h (y.fn z)) (hp : Judges Γ p (z.fn (.univ j)))
    (hu : Judges Γ u (Display.sections y p h)) :
    Judges Γ (after x u f) (Display.sections x p (after x h f)) := by
  have l := Display.sectionAt (Display.sectionWk hu x) ((hf.wkFn x).applyFn .here)
  have t := Display.sectionBodyTyped hp (hx.after hg hf)
  apply Judges.lam hx
  refine l.conv t (.two (.refl _) ?_)
  rw [Display.eval, wk_after]
  exact (afterBeta _ _ _ _).symm

theorem restrictTyped (n : Nat) (hx : Judges Γ x (.univ i)) (hy : Judges Γ y (.univ j))
    (hf : Judges Γ f (x.fn y)) (hh : Judges Γ h (y.fn z))
    (hp : Judges Γ p ((cubes n z).fn (.univ k))) (hu : Judges Γ u (tested n y p h)) :
    Judges Γ (restrict n x f u) (tested n x p (after x h f)) := by
  have l := pullSections (cubesTyped n hx) (actTyped n hx hf) (actTyped n hy hh) hp hu
  refine l.conv (testedTyped n hx hp (hx.after hh hf)) ?_
  exact .bind (.refl _) (.two (.refl _) (.two (convWk (actAfter n x y h f).symm) (.refl _)))

end RSTT.FlatParameters.Cocart
