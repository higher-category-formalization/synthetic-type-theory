import FlatParameters.RhoFamily

/-! Use genuine arrows in the total space as the labels over which restriction is tested. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Family
open Triangular (F context)
open Squares (A X stage)
def whole := Form.sum X (app A)
def arrows := arr I whole
def overEdge (f : Form) := lam I fun i => app A (fst (app f i))
def picked (f : Form) := lam I fun i => snd (app f i)
def isLocal := lam arrows fun f =>
  app (lam (TT.dsections (overEdge f)) (TT.localEdge (overEdge f))) (picked f)
def baseEdge (f i : Form) := app f (TT.triangleAt i lo (app low i))
def assemble (f y : Form) := lam I fun i =>
  pair whole (baseEdge f i) (app (fst y) i)
def sumSpace (a p : Form) := Form.sum a (app p)
def boundary := sumSpace triangles Q
def edge := lam boundary fun z => assemble (fst z) (snd z)

variable (Γ : Env) (n : Nat)

theorem xTyped : Judges (stage Γ n) (X 5) (.univ n) :=
  (((Squares.pointTyped Γ n).wk _).wk _).wk _
theorem aTyped : Judges (stage Γ n) (A 5) ((X 5).fn (.univ 0)) :=
  (((Squares.familyTyped Γ n).wkFn _).wkFn _).wkFn _
theorem totalTyped : Judges (stage Γ n) (whole 5) (.univ n) :=
  by
    have h := Display.totalTyped (xTyped Γ n) (aTyped Γ n)
    rw [Nat.max_zero] at h
    exact h
theorem arrowsTyped : Judges (stage Γ n) (arrows 5) (.univ n) :=
  Judges.fn (.basic .interval) (totalTyped Γ n)
theorem boundaryTyped : Judges (stage Γ n) (boundary 5) (.univ n) :=
  by
    have h := Display.totalTyped (Triangular.inputTyped Γ n) (qTyped Γ n)
    rw [Nat.max_zero] at h
    exact h

theorem predTyped : Judges (stage Γ n) (isLocal 5) (arr arrows (U 0) 5) := by
  let Δ := (stage Γ n).bind (arrows 5)
  have y : Judges Δ (F 6) ((I 0).fn (whole 6)) := Judges.here
  have z := (y.wkFn (I 0)).applyFn Judges.here
  have t := ((aTyped Γ n).wkFn (arrows 5)).wkFn (I 0)
  have d : Judges Δ (overEdge F 6) LocalSelection.edge :=
    .lam (.basic .interval) (t.applyFn z.fst)
  have f : Judges Δ (picked F 6) (TT.dsections (overEdge F) 6) :=
    .lam (.basic .interval) (z.snd.conv
      ((d.wk (I 0)).app Judges.here) (.symm .beta))
  have m : Judges (Δ.bind LocalSelection.edge)
      (lam (TT.dsections (free 0)) (TT.localEdge (free 0)) 1)
      (arr (TT.dsections (free 0)) (U 0) 1) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)
  exact .lam (arrowsTyped Γ n) ((m.inst d).app f)

end Family
end RSTT.FlatParameters.Derivation.Promotion.Rho
