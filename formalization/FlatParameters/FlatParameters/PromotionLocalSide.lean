import FlatParameters.PromotionRecovery

/-! The normalized bottom section is locally cocartesian on its own row. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

namespace Rows

def location := TT.dsections A 5
def locTest := TT.localEdge A (free 5) 6
def selected := chosen H (free 4) 5
def recovered := lhs D H (free 4) 5

theorem test (Γ : Env) : Judges ((atData Γ).bind location) locTest (.univ 0) :=
  ofOld (TT.checked 150 rfl) (Extends.bind (entriesAt Γ) _)

theorem reindexBeta :
    Conv (TT.localEdge idLine (chosen H (free 4)) 5) (TT.localEdge A (chosen H (free 4)) 5) :=
  ((conversion _ _ 85).get (by decide +kernel)).down

theorem atIdentity (Γ : Env) :
    Judges (atData Γ) (snd (snd datum) 5) (TT.localEdge A (chosen H (free 4)) 5) := by
  have h : Judges (atData Γ) (snd (snd datum) 5) (TT.localEdge idLine (chosen H (free 4)) 5) :=
    (datumTyped Γ).snd.snd
  exact h.conv ((test Γ).inst (idTyped Γ)) reindexBeta

def recoveredPath := RSTT.FlatParameters.reverse 0 location recovered selected
  (.two .app (sidePath.wk 0) (.var 0))
def localProof := RSTT.FlatParameters.transport 0 location selected locTest
  (snd (snd datum) 5) recovered recoveredPath

theorem localProofTyped (Γ : Env) :
    Judges (atData Γ) localProof (TT.localEdge A (lhs D H (free 4)) 5) := by
  have v := ((sidePathTyped Γ).wk (X 4)).app (Judges.here (Γ:=context Γ) (a:=X 4))
  have p := Judges.reverse (sectionType Γ) (canonicalTyped Γ) (idTyped Γ) v
  exact Judges.transport (sectionType Γ) (idTyped Γ) (test Γ) (atIdentity Γ) (canonicalTyped Γ) p

end Rows

def localSide := Expr.bind .lam Input.d (.bind .lam Input.h
  (.bind .lam (Rows.J 2) (.bind .lam (Rows.C 3) (.bind .lam (Rows.X 4) Rows.localProof))))

def localSideType := all (domain I) fun d => all (rows d) fun w =>
  let a := bottom I lo d
  arr (TT.innerAt (lam I fun _ => a)) (arr (constantValue I lo a (take d w))
    (all (app a lo) fun x => TT.localEdge a (Rows.lhs d w x)))

theorem localSideTyped (Γ : Env) : Judges Γ localSide (localSideType 0) := by
  have h := ((Rows.objectTyped Γ).wk (Rows.J 2)).wk (Rows.C 3)
  exact .lam (Input.dTyped Γ) (.lam (Input.hTyped Γ) (.lam (Rows.innerTyped Γ)
    (.lam ((Rows.constantTyped Γ).wk (Rows.J 2)) (.lam h (Rows.localProofTyped Γ)))))

end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
