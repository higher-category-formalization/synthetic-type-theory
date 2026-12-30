import FlatParameters.PromotionUnits

namespace RSTT.FlatParameters.Derivation.Promotion.Computation
open TT TT.Form TT.Induction Disjunction Horn Geometry Corners.Trace
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def close (p : Expr) := Expr.bind .lam Input.d (.bind .lam Input.h
  (.bind .lam segments (.bind .lam complete p)))

def under (test : Form → Form → Form) := all (domain I) fun d => all (rows d) fun w =>
  arr (segals d) (arr (rezks d) (test d w))

theorem abstractTyped {Γ : Env} {p : Expr} {test : Form → Form → Form}
    (h : Judges (data Γ) p (test D H 4)) : Judges Γ (close p) (under test 0) :=
  .lam (Input.dTyped Γ) (.lam (Input.hTyped Γ)
    (.lam (segmentsTyped Γ) (.lam (completeTyped Γ) h)))

def useRule (p : Expr) := Expr.two .app (evaluate p (.var 3) (.var 2)) atTop

def marking := close (useRule startLocal)
def boundary := close (useRule boundLocal)
def side := close (.bind .lam (Rows.J 4) (evaluate
  ((evaluate Corners.Trace.localSide (.var 3) (.var 2)).wk 0) (.var 0) (atBase.wk 0)))

def markAt (d w : Form) := markedAt I lo low d (normalized d (select d w))
def boundAt (d w : Form) := two bearing d (normalized d (select d w))
def sideAt (d w : Form) :=
  let a := bottom I lo d
  arr (TT.innerAt (lam I fun _ => a)) (all (app a lo) fun x => TT.localEdge a (Rows.lhs d w x))

theorem squareTyped (Γ : Env) : Judges (data Γ) (.var 3) Input.d :=
  (((Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h).wk segments).wk complete
theorem liftsTyped (Γ : Env) : Judges (data Γ) (.var 2) (rows D 4) :=
  ((Judges.here (Γ:=Γ.bind Input.d) (a:=Input.h)).wk segments).wk complete

theorem markingTyped (Γ : Env) : Judges Γ marking (under markAt 0) := by
  apply abstractTyped
  have s := ((startLocalTyped (data Γ)).app (squareTyped Γ)).app (liftsTyped Γ)
  exact s.app (atTopTyped Γ)
theorem boundaryTyped (Γ : Env) : Judges Γ boundary (under boundAt 0) := by
  apply abstractTyped
  have s := ((boundLocalTyped (data Γ)).app (squareTyped Γ)).app (liftsTyped Γ)
  exact s.app (atTopTyped Γ)

theorem sideTyped (Γ : Env) : Judges Γ side (under sideAt 0) := by
  apply abstractTyped
  have s := ((Corners.Trace.localSideTyped (data Γ)).app (squareTyped Γ)).app (liftsTyped Γ)
  have i := ((Rows.innerTyped Γ).wk segments).wk complete
  exact .lam i (((s.wk (Rows.J 4)).app .here).app ((atBaseTyped Γ).wk _))

end RSTT.FlatParameters.Derivation.Promotion.Computation
