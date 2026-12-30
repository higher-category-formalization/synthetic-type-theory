import FlatParameters.GluingSquare
import FlatParameters.InnerTriangle

/-! The zero cut of an inner family over the original simplex.
The assumption on the interval concerns only maps I → I. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

def meet := constant .meet
def join := constant .join

def joined := Expr.two .app (evaluate (evaluate (aboveTerm 0) (I 0) (meet 0)) (join 0)
  (.basic .meetComm)) (.basic .joinAbsorb)

theorem joinedTyped (Γ : Env) : Judges Γ joined (aboveJoin I meet join 0) := by
  have v : Judges Γ (aboveTerm 0) (aboveType 0) := aboveChecked.closed 0 Γ
  exact ((((v.app (.basic .interval)).app (.basic .meet)).app (.basic .join)).app
    (.basic .meetComm)).app (.basic .joinAbsorb)

def capped := evaluate (evaluate (evaluate (evaluate
    (.two .app (highTerm 0) (aboveTerm 0)) (I 0) (hi 0))
    (meet 0) (join 0)) (.basic .meetComm) (.basic .joinComm))
    (.basic .joinAbsorb) (.basic .leTop)

theorem cappedTyped (Γ : Env) : Judges Γ capped (capJoin I hi join 0) := by
  have v : Judges Γ (.two .app (highTerm 0) (aboveTerm 0)) (highType 0) :=
    (highChecked.app aboveChecked).closed 0 Γ
  exact (((((((v.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app
    (.basic .join)).app (.basic .meetComm)).app (.basic .joinComm)).app
      (.basic .joinAbsorb)).app (.basic .leTop)

def unary := endpoint I hi meet
def boundRule := evaluate (evaluate (evaluate (.two .app (squareTerm 0) (moveBounds 0))
  (I 0) (hi 0)) (meet 0) (join 0)) joined capped

theorem boundRuleTyped (Γ : Env) : Judges Γ boundRule (arr unary (squareBounds I hi meet) 0) := by
  have v : Judges Γ (.two .app (squareTerm 0) (moveBounds 0)) (squareType 0) :=
    (squareChecked.app boundsChecked).closed 0 Γ
  have s := (((v.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app (.basic .join)
  have l := joinedTyped Γ
  have h := cappedTyped Γ
  exact (s.app l).app h

def rawRule := all (op I) (onShape I lo hi meet)
def specialize := Expr.two .app (evaluate (evaluate (evaluate proved (I 0) (lo 0)) (hi 0)
  (meet 0)) (.basic .intervalSet) (.basic .botLe)) (.basic .meetComm)

theorem specializeTyped (Γ : Env) : Judges Γ specialize (arr (squareBounds I hi meet) rawRule 0) := by
  have v := provedTyped Γ
  have r := (((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  exact ((r.app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .meetComm)

def cutSquare (v : Expr) := Expr.two .app specialize (.two .app boundRule v)

theorem rawTyped {Γ : Env} {v : Expr} (hv : Judges Γ v (unary 0)) :
    Judges Γ (cutSquare v) (rawRule 0) := by
  have w := (boundRuleTyped Γ).app hv
  exact (specializeTyped Γ).app w

end RSTT.FlatParameters.Derivation.GluingHorn
