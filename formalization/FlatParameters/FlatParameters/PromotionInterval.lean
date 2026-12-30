import FlatParameters.PromotionAssemble

/-! Concrete formulas over the bounded distributive lattice. -/

namespace RSTT.FlatParameters.Derivation.Promotion
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

def meet := constant .meet
def join := constant .join
def low := constant .botLe
def same := constant .leSelf
def uniq := constant .orderUnique

def starts := three (four beginOp I lo meet join) low (constant .meetComm) (constant .joinAbsorb)
def stops := four (four endOp I hi meet join) (constant .leTop)
  (constant .meetComm) (constant .joinComm) (constant .joinAbsorb)

theorem startsTyped (Γ : Env) : Judges Γ (starts 0) (fromPoint I lo meet join 0) := by
  have g : Judges Γ (beginOp 0) (baseType 0) := beginReady.closed 0 Γ
  have q := (((g.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app (.basic .join)
  exact ((q.app (.basic .botLe)).app (.basic .meetComm)).app (.basic .joinAbsorb)
theorem stopsTyped (Γ : Env) : Judges Γ (stops 0) (toPoint I hi meet join 0) := by
  have g : Judges Γ (endOp 0) (targetType 0) := endReady.closed 0 Γ
  have q := (((g.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app (.basic .join)
  exact (((q.app (.basic .leTop)).app (.basic .meetComm)).app (.basic .joinComm)).app
    (.basic .joinAbsorb)

def toInterval (w : Expr) :=
  evaluate (evaluate (evaluate (evaluate (evaluate w (I 0) (lo 0)) (hi 0) (meet 0))
    (join 0) (low 0)) (same 0) (uniq 0)) (starts 0) (stops 0)
def onTriangles (w : Expr) :=
  evaluate (evaluate (evaluate w (I 0) (lo 0)) (meet 0) (low 0)) (same 0) (uniq 0)
def normalization :=
  evaluate (evaluate (evaluate (evaluate (evaluate unitOp (I 0) (lo 0)) (hi 0) (meet 0))
    (join 0) (same 0)) (.basic .joinAbsorb) (.basic .intervalSet)) (starts 0) (stops 0)

def initSpec := firstCase I lo meet low same
def conditionSpec := secondCase I lo meet low same uniq
def normSpec := forUnit I lo hi meet join same starts stops

theorem initTyped (Γ : Env) : Judges Γ (onTriangles (vertexTerm 0)) (initSpec 0) := by
  have v : Judges Γ (vertexTerm 0) (headLaw 0) := vertexChecked.closed 0 Γ
  exact (((((v.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)
theorem conditionTyped (Γ : Env) : Judges Γ (onTriangles selectOp) (conditionSpec 0) := by
  have v : Judges Γ selectOp (atBoundary 0) := atBoundaryReady.closed 0 Γ
  exact (((((v.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

theorem normalizationTyped (Γ : Env) : Judges Γ normalization (normSpec 0) := by
  have v : Judges Γ unitOp (constantType 0) := unitReady.closed 0 Γ
  have h := (((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have p := (((h.app (.basic .join)).app (.basic .leSelf)).app (.basic .joinAbsorb)).app
    (.basic .intervalSet)
  exact (p.app (startsTyped Γ)).app (stopsTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion
