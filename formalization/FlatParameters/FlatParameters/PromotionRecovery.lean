import FlatParameters.PromotionSide

/-! Identify the normalized side with the selected edge over the identity. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

namespace Rows

def idLine := horizontal D lo (ident I)
theorem entriesAt (Γ : Env) : Extends (atData Γ) [X 4,C 3,J 2,Input.h,Input.d] :=
  Extends.bind (Extends.bind (Extends.bind (ext Γ) _) _) _

theorem canonicalTyped (Γ : Env) :
    Judges (atData Γ) (lhs D H (free 4) 5) (TT.dsections A 5) := by
  have x : Judges (atData Γ) (.var 0) (X 5) := Judges.here
  have hs : Judges (atData Γ) (two D lo lo 5) (.univ 0) := ofOld (TT.checked 85 rfl) (entriesAt Γ)
  have w := (((sideTyped Γ).wk (J 2)).wk (C 3)).wk (X 4)
  exact w.app (x.conv hs .beta)

theorem sectionType (Γ : Env) : Judges (atData Γ) (TT.dsections A 5) (.univ 0) :=
  ofOld (TT.checked 100 rfl) (entriesAt Γ)

def datum := three H lo (ident I) (free 4)
def datumType := Form.sum (TT.dsections idLine) fun f =>
  Form.prod (eq (app f lo) (free 4)) (TT.localEdge idLine f)

theorem datumTyped (Γ : Env) : Judges (atData Γ) (datum 5) (datumType 5) := by
  have v : Judges (atData Γ) (two H lo (ident I) 5) (TT.hasLocal idLine 5) :=
    ofOld (TT.checked 120 rfl) (entriesAt Γ)
  have x : Judges (atData Γ) (.var 0) (X 5) := Judges.here
  have h : Judges (atData Γ) (app idLine lo 5) (.univ 0) := ofOld (TT.checked 85 rfl) (entriesAt Γ)
  have y := x.conv h ((conversion _ _ 40).get (by decide +kernel)).down
  exact v.app y

theorem idTyped (Γ : Env) : Judges (atData Γ) (chosen H (free 4) 5) (TT.dsections A 5) :=
  (datumTyped Γ).fst.conv (sectionType Γ) ((conversion _ _ 40).get (by decide +kernel)).down

theorem expandedTyped (Γ : Env) :
    Judges (atData Γ) (target H (free 4) 5) (TT.dsections A 5) :=
  .lam (.basic .interval) (((idTyped Γ).wk (I 0)).app Judges.here)

def law (d w : Form) := all (app (bottom I lo d) lo) fun x => eq (lhs d w x) (chosen w x)
def point := concat 0 (TT.dsections A 5) (lhs D H (free 4) 5) (target H (free 4) 5)
  (chosen H (free 4) 5) (.two .app (compare.wk 0) (.var 0)) (.one .eta (chosen H (free 4) 5))
def sidePath := Expr.bind .lam (X 4) point

theorem sidePathTyped (Γ : Env) : Judges (context Γ) sidePath (law D H 4) := by
  have hx : Judges (context Γ) (X 4) (.univ 0) := ((objectTyped Γ).wk (J 2)).wk (C 3)
  have h : Judges (context Γ) (actualL 4) (.univ 0) :=
    .pi hx (.ident (sectionType Γ) (canonicalTyped Γ) (expandedTyped Γ))
  have u := (rawTyped Γ).conv h rawBeta
  exact .lam hx (Judges.concat (sectionType Γ) (canonicalTyped Γ) (expandedTyped Γ)
    (idTyped Γ) ((u.wk (X 4)).app Judges.here) (idTyped Γ).piEta)

end Rows

def onSquare := Expr.bind .lam Input.d (.bind .lam Input.h
  (.bind .lam (Rows.J 2) (.bind .lam (Rows.C 3) Rows.sidePath)))

def onSquareType := all (domain I) fun d => all (rows d) fun w =>
  let a := bottom I lo d
  arr (TT.innerAt (lam I fun _ => a)) (arr (constantValue I lo a (take d w)) (Rows.law d w))

theorem onSquareTyped (Γ : Env) : Judges Γ onSquare (onSquareType 0) :=
  .lam (Input.dTyped Γ) (.lam (Input.hTyped Γ) (.lam (Rows.innerTyped Γ)
    (.lam ((Rows.constantTyped Γ).wk (Rows.J 2)) (Rows.sidePathTyped Γ))))

end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
