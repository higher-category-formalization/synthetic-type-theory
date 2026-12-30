import FlatParameters.PromotionSquareRows

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def atTriangle := lam TT.simplex fun t => two Q (fst (snd t)) lo
def rowTest (d : Form) := TT.innerAt (lam I fun _ => bottom I lo d)
def rawTest := Expr.two .app Triangle.hornTest (after Triangle.shape (A 6) (atTriangle 6))
def fill := app V atTriangle
def assign : Sub := Transpose.add (Transpose.add (fun _ => .univ 0) (Y 6)) (selected 6)

theorem rowTestBeta : Conv rawTest (rowTest Y 6) :=
  ((conversion _ _ 55).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem assigned : SubOK (Input.stage .empty) (context Γ n) assign := by
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact rowsTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact yTyped Γ n)
  intro k a ρ z
  cases z.1

theorem probeTyped : Judges (context Γ n) (atTriangle 6) (Triangle.shape.fn (X 6)) := by
  have t := Judges.here (Γ:=context Γ n) (a:=Triangle.shape)
  have p := (atPlane Γ n).wk Triangle.shape
  exact .lam (Triangle.shapeTyped _) ((p.app t.snd.fst).app (.basic .lo))

theorem fillTyped : Judges (context Γ n) (fill 6) (rowTest Y 6) := by
  have u : Judges (context Γ n) (fill 6) rawTest := (atInner Γ n).app (probeTyped Γ n)
  have k : Judges (context Γ n) (rowTest Y 6) (.univ 0) :=
    (Corners.Trace.Rows.innerTyped .empty).replace (assigned Γ n)
  exact u.conv k rowTestBeta

end RSTT.FlatParameters.Derivation.Promotion.Squares
