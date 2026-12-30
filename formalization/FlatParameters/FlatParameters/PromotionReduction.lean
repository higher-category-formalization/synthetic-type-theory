import FlatParameters.PromotionAtData

/-! The only remaining geometric input is the recovery of each locally based triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

open Corners.Trace
open Corners.Trace.Rows (D H)

def block (k : Expr) :=
  Expr.bind .lam Input.d (.bind .lam Input.h (.bind .lam (rez 2) (.bind .lam (seg 3)
    (.bind .lam (Rows.J 4) (.bind .lam (Rows.C 5) (.bind .lam (unit 6) k))))))
def reconstruction (d w : Form) :=
  reconstruct I lo meet low same uniq d (M d w) (Q d)
def allLocal (d : Form) :=
  universal I lo meet low same uniq d (Q d)

def criterionOp := block ready
def squareRule := all (domain I) fun d => all (rows d) fun w =>
  let a := bottom I lo d
  arr (Pointed.given a) (arr (Realization.segal a)
    (arr (TT.innerAt (lam I fun _ => a)) (arr (constantValue I lo a (take d w))
    (arr (literalUnit d w) (arr (reconstruction d w) (allLocal d))))))

theorem squareRuleTyped (Γ : Env) : Judges Γ criterionOp (squareRule 0) := by
  have r := rezTyped Γ
  have s := (segTyped Γ).wk (rez 2)
  have j := ((Rows.innerTyped Γ).wk (rez 2)).wk (seg 3)
  have c := (((Rows.constantTyped Γ).wk (rez 2)).wk (seg 3)).wk (Rows.J 4)
  have u := ((((Input.unitTyped Γ).wk (rez 2)).wk (seg 3)).wk (Rows.J 4)).wk (Rows.C 5)
  exact .lam (Input.dTyped Γ) (.lam (Input.hTyped Γ) (.lam r (.lam s (.lam j
    (.lam c (.lam u (readyTyped Γ)))))))

end RSTT.FlatParameters.Derivation.Promotion.Extension
