import FlatParameters.PromotionLocalSide

/-! The same normalized side occurs in the side comparison, the
local lifting law and the explicit extension calculation. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Corners.Trace
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace SideExamples

def side (d w x : Form) := app (Geometry.canonical I lo d low (normalized d (select d w))) x
def assumptions (test : Form → Form → Form → Form → Form) :=
  all (domain I) fun d => all (rows d) fun w =>
  let a := lam I fun j => two d j lo
  arr (TT.innerAt (lam I fun _ => a)) (arr (constantValue I lo a (take d w))
    (all (app a lo) (test d w a)))

example (Γ : Env) :
    Judges Γ onSquare (assumptions (fun d w _ x =>
      eq (side d w x) (fst (three w lo (lam I id) x))) 0) :=
  onSquareTyped Γ

example (Γ : Env) :
    Judges Γ localSide (assumptions (fun d w a x =>
      TT.localEdge a (side d w x)) 0) :=
  localSideTyped Γ

example (Γ : Env) :
    Judges (Rows.atData Γ) Rows.localProof
      (all (TT.dsections Rows.A) (fun g =>
        let f := side Rows.D Rows.H (free 4)
        all (eq (app f lo) (app g lo)) fun p =>
          contr (Form.fiber (TT.dtriangle Rows.A) (TT.toBoundary Rows.A) (TT.sides Rows.A f g p)))
        5) :=
  Rows.localProofTyped Γ

end SideExamples
