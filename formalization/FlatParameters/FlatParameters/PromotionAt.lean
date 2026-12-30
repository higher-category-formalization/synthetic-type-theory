import FlatParameters.PromotionInterval
import FlatParameters.PromotionPredicate

namespace RSTT.FlatParameters.Derivation.Promotion
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5000000

def bearing := six encode I lo meet low same uniq
def source := withMatrix all I meet same fun d t _ => two bearing d t
def normalized (d t : Form) := move I lo hi meet join starts stops d t
def atStart := transportData all I lo hi fun d t _ =>
  markedAt I lo low d (normalized d t)
def atRim := transportData all I lo hi fun d t _ =>
  two bearing d (normalized d t)

theorem bearingTyped (Γ : Env) : Judges Γ (bearing 0) (testType I meet 0) := by
  have v : Judges Γ (encode 0) (encodeType 0) := encodeChecked.closed 0 Γ
  exact (((((v.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)
theorem sourceTyped (Γ : Env) : Judges Γ (onTriangles selectOp) (source 0) := by
  have v : Judges Γ selectOp (viaTest 0) := viaReady.closed 0 Γ
  exact (((((v.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

def start := evaluate (toInterval (firstTerm 0)) normalization (onTriangles (vertexTerm 0))
def bound := Expr.two .app (evaluate (toInterval (secondTerm 0)) normalization (bearing 0))
  (onTriangles selectOp)

theorem startTyped (Γ : Env) : Judges Γ start (atStart 0) := by
  have v : Judges Γ (firstTerm 0) (firstSpec 0) := firstChecked.closed 0 Γ
  have h := (((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have g := (((h.app (.basic .join)).app (.basic .botLe)).app (.basic .leSelf)).app
    (.basic .orderUnique)
  have p : Judges Γ (toInterval (firstTerm 0)) (arr normSpec (arr initSpec atStart) 0) :=
    (g.app (startsTyped Γ)).app (stopsTyped Γ)
  exact (p.app (normalizationTyped Γ)).app (initTyped Γ)

theorem boundTyped (Γ : Env) : Judges Γ bound (atRim 0) := by
  have v : Judges Γ (secondTerm 0) (secondSpec 0) := secondChecked.closed 0 Γ
  have h := (((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have g := (((h.app (.basic .join)).app (.basic .botLe)).app (.basic .leSelf)).app
    (.basic .orderUnique)
  have p := (g.app (startsTyped Γ)).app (stopsTyped Γ)
  have q : Judges Γ (evaluate (toInterval (secondTerm 0)) normalization (bearing 0))
      (arr source atRim 0) := (p.app (normalizationTyped Γ)).app (bearingTyped Γ)
  exact q.app (sourceTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion
