import FlatParameters.Diagram38Center

/-! The center evaluation, the two inverse maps and their interaction
with slices at a variable point of the interval. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Interval
open TT
open RelativeGluing (Product productTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
variable {Γ : Env} {y f g a j : Expr}

def inclusion := Expr.bind .lam I (.pack (Product X) center (.var 0))
def second := Expr.bind .lam (Product X) (.one .snd (.var 0))
def axis (j : Expr) := Expr.bind .lam X (.pack (Product X) (.var 0) (j.wk 0))

def evaluate (y : Expr) := pre I (Product X) y inclusion
def project (y : Expr) := pre (Product X) I y second
def slice (y j : Expr) := pre X (Product X) y (axis j)
def atCenter (y : Expr) := Expr.bind .lam (X.fn y) (.two .app (.var 0) center)
def constant (y : Expr) := Expr.bind .lam y (.bind .lam X (.var 1))

theorem inclusionTyped (Γ : Env) : Judges Γ inclusion (I.fn (Product X)) :=
  .lam (.basic .interval) (.pack (productTyped (xTyped _)) (centerTyped _) .here)
theorem secondTyped (Γ : Env) : Judges Γ second ((Product X).fn I) :=
  .lam (productTyped (xTyped _)) (.snd (.here (a:=Product X)))
theorem axisTyped (hj : Judges Γ j I) : Judges Γ (axis j) (X.fn (Product X)) :=
  .lam (xTyped _) (.pack (productTyped (xTyped _)) .here (hj.wk _))

variable (hy : Judges Γ y (.univ 1))
include hy
theorem evaluateTyped : Judges Γ (evaluate y) (((Product X).fn y).fn (I.fn y)) :=
  Judges.pre (.basic .interval) (productTyped (xTyped _)) hy (inclusionTyped _)
theorem projectTyped : Judges Γ (project y) ((I.fn y).fn ((Product X).fn y)) :=
  Judges.pre (productTyped (xTyped _)) (.basic .interval) hy (secondTyped _)
theorem sliceTyped (hj : Judges Γ j I) :
    Judges Γ (slice y j) (((Product X).fn y).fn (X.fn y)) :=
  Judges.pre (xTyped _) (productTyped (xTyped _)) hy (axisTyped hj)
theorem atCenterTyped : Judges Γ (atCenter y) ((X.fn y).fn y) := by
  have u := Judges.here (Γ:=Γ) (a:=X.fn y)
  rw [wk_fn] at u
  exact .lam ((xTyped Γ).fn hy) (u.applyFn (centerTyped _))
theorem constantTyped : Judges Γ (constant y) (y.fn (X.fn y)) := by
  rw [Expr.fn,wk_fn]
  exact .lam hy (.lam (xTyped _) ((Judges.here (a:=y)).wk X))
omit hy

theorem inclusionBeta (j : Expr) :
    Conv (.two .app inclusion j) (.pack (Product X) center j) := .beta
theorem axisBeta (j a : Expr) :
    Conv (.two .app (axis j) a) (.pack (Product X) a j) := by
  apply Conv.trans .beta
  rw [Expr.subst,Expr.sub_wk]
  exact .refl _
theorem centerBeta (y f : Expr) : Conv (.two .app (atCenter y) f) (.two .app f center) := .beta
theorem constantBeta (y a : Expr) :
    Conv (.two .app (constant y) a) (.bind .lam X (a.wk 0)) := .beta

theorem preAt (a b c f g j : Expr) :
    Conv (.two .app (.two .app (pre a b c f) g) j) (.two .app g (.two .app f j)) :=
  .trans (.two (preBeta _ _ _ _ _) (.refl _)) (afterBeta _ _ _ _)

theorem evaluateBeta (y f j : Expr) :
    Conv (.two .app (.two .app (evaluate y) f) j)
      (.two .app f (.pack (Product X) center j)) :=
  .trans (preAt _ _ _ _ _ _) (.two (.refl _) (inclusionBeta j))
theorem projectBeta (y g a j : Expr) :
    Conv (.two .app (.two .app (project y) g) (.pack (Product X) a j)) (.two .app g j) :=
  .trans (preAt _ _ _ _ _ _) (.two (.refl _) (.trans .beta .snd))
theorem sliceBeta (y j f a : Expr) :
    Conv (.two .app (.two .app (slice y j) f) a)
      (.two .app f (.pack (Product X) a j)) :=
  .trans (preAt _ _ _ _ _ _) (.two (.refl _) (axisBeta j a))

theorem evaluateSlice (y f j : Expr) :
    Conv (.two .app (atCenter y) (.two .app (slice y j) f))
      (.two .app (.two .app (evaluate y) f) j) :=
  .trans (centerBeta _ _) (.trans (sliceBeta _ _ _ _) (evaluateBeta _ _ _).symm)

theorem sub_axis (s : Sub) (j : Expr) : sub s (axis j) = axis (sub s j) := by
  simp only [axis,sub,sub_wk]; rfl
theorem wk_axis (j : Expr) : (axis j).wk 0 = axis (j.wk 0) := by
  simp only [wk_subst,sub_axis]
theorem sub_project (s : Sub) (y : Expr) : sub s (project y) = project (sub s y) := by
  rw [project,sub_pre]; rfl
theorem sub_evaluate (s : Sub) (y : Expr) : sub s (evaluate y) = evaluate (sub s y) := by
  rw [evaluate,sub_pre]; rfl
theorem sub_atCenter (s : Sub) (y : Expr) : sub s (atCenter y) = atCenter (sub s y) := by
  rw [atCenter,sub,sub_fn]; rfl
theorem sub_constant (s : Sub) (y : Expr) : sub s (constant y) = constant (sub s y) := rfl
theorem sub_slice (s : Sub) (y j : Expr) : sub s (slice y j) = slice (sub s y) (sub s j) := by
  rw [slice,sub_pre,sub_axis]; rfl

theorem projectSlice (y g j : Expr) :
    Conv (.two .app (slice y j) (.two .app (project y) g))
      (.two .app (constant y) (.two .app g j)) := by
  refine .trans (preBeta _ _ _ _ _) (.trans ?_ (constantBeta _ _).symm)
  refine .bind (.refl _) ?_
  rw [wk_axis]
  have u := convWk (preBeta (Product X) I y second g)
  rw [wk_after] at u
  refine .trans (.two u (axisBeta (j.wk 0) _)) ?_
  exact .trans (afterBeta _ _ _ _) (.two (.refl _) (.trans .beta .snd))

end RSTT.FlatParameters.Derivation.Diagram38.Interval
