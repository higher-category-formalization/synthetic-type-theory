import FlatParameters.RhoStandard

/-! Compute the two displayed types above a fixed triangle and recover the map on sections. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

def F := free 5
def old := frame.old Triangular.compareTerm A F
def new := frame.updated X A F
def updated := app outBase F
def previous := app Family.Q F
def matchingType := Family.mapping Family.triangles Family.Q outBase
def caseLaw (n : Nat) := all Family.triangles fun f =>
  isEquiv (frame.old Triangular.compareTerm A f) (frame.updated X A f)
    (frame.operation Triangular.compareTerm (turnOp n) X A f)
def aligned (n : Nat) := equivalent Family.triangles Family.Q outBase (correspondence n)
def specialized (n : Nat) := evaluate
  (evaluate (onTriangles (oneBoundary n)) (Triangular.compareTerm 0) (turnOp n 0))
  (X 5) (A 5)

theorem oldBeta : Conv (old 6) (previous 6) :=
  ((conversion _ _ 95).get (by decide +kernel)).down
theorem newBeta : Conv (new 6) (updated 6) :=
  ((conversion _ _ 95).get (by decide +kernel)).down
theorem wkConv {x y : Expr} (e : Conv x y) : Conv (x.wk 0) (y.wk 0) := by
  simpa only [rename_succ] using e.ren Nat.succ
theorem mapBeta : Conv (oldToNew frame Triangular.compareTerm X A 5) (matchingType 5) :=
  .bind (.refl _) (.bind oldBeta (wkConv newBeta))
theorem stepBeta (n : Nat) : Conv (caseLaw n 5) (aligned n 5) := by
  let f := frame.operation Triangular.compareTerm (turnOp n) X A F
  have v : Conv (f 6) (app (correspondence n) F 6) := .symm .beta
  let t := isEquiv (free 0) (free 1) (free 2) 3
  let sub0 := Transpose.add (Transpose.add (Transpose.add (fun _ => Expr.univ 0)
    (old 6)) (new 6)) (f 6)
  let sub1 := Transpose.add (Transpose.add (Transpose.add (fun _ => Expr.univ 0)
    (previous 6)) (updated 6)) (app (correspondence n) F 6)
  apply Conv.bind (.refl _)
  exact convSub (s:=sub0) (t:=sub1) (by
    intro i
    match i with
    | 0 => exact v
    | 1 => exact newBeta
    | 2 => exact oldBeta
    | _+3 => exact .refl _) t

variable (Γ : Env) (n : Nat)
theorem outTyped (hr : Judges (stage Γ n) (res 5) (arr Family.triangles base 5))
    (hp : Judges (stage Γ n) (displayed 5) (arr base (U 0) 5)) :
    Judges (stage Γ n) (outBase 5) (arr Family.triangles (U 0) 5) := by
  have x := ((hr.wk (Family.triangles 5)).app (Triangular.feature Γ n))
  exact .lam (Triangular.inputTyped Γ n) ((hp.wk (Family.triangles 5)).app x)
theorem mappingTyped
    (q : Judges (stage Γ n) (outBase 5) (arr Family.triangles (U 0) 5)) :
    Judges (stage Γ n) (matchingType 5) (.univ n) := by
  have f := Triangular.feature Γ n
  have a := ((Family.qTyped Γ n).wk (Family.triangles 5)).app f
  have b := (q.wk (Family.triangles 5)).app f
  have z := Judges.pi (Triangular.inputTyped Γ n) (Judges.fn a b)
  simp only [Nat.max_zero] at z
  exact z
theorem alignedTyped
    (q : Judges (stage Γ n) (outBase 5) (arr Family.triangles (U 0) 5))
    (m : Judges (stage Γ n) (correspondence n 5) (matchingType 5)) :
    Judges (stage Γ n) (aligned n 5) (.univ n) := by
  have f := Triangular.feature Γ n
  have a := ((Family.qTyped Γ n).wk (Family.triangles 5)).app f
  have b := (q.wk (Family.triangles 5)).app f
  have h := (m.wk (Family.triangles 5)).app f
  have z := Judges.pi (Triangular.inputTyped Γ n) (invertibleTyped a b h)
  simp only [Nat.max_zero] at z
  exact z

end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
