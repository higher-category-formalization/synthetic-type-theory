import FlatParameters.Diagram38Contraction

/-! Reduction from diagrams based at the large contractible type X
to ordinary intervals by the designated evaluations and projections. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Interval
open TT
open RelativeGluing (Product productTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
variable {Γ : Env} {y f g a j : Expr}

def maps (y : Expr) := X.fn y
def lines (y : Expr) := (Product X).fn y

def lineLeft (y : Expr) := Expr.bind .lam (lines y) (linePath (y.wk 0) (.var 0))
def lineRight (y : Expr) := Expr.bind .lam (I.fn y) (.one .eta (.var 0))
def pointLeft (y : Expr) := Expr.bind .lam (maps y) (pointPath (y.wk 0) (.var 0))
def pointRight (y : Expr) := Expr.bind .lam y (.one .refl (.var 0))

variable (hy : Judges Γ y (.univ 1))
include hy

theorem mapsTyped : Judges Γ (maps y) (.univ 1) := (xTyped Γ).fn hy
theorem linesTyped : Judges Γ (lines y) (.univ 1) := (productTyped (xTyped Γ)).fn hy
theorem arrowsTyped : Judges Γ (I.fn y) (.univ 1) := (Judges.basic .interval).fn hy

theorem lineLeftTyped : Judges Γ (lineLeft y) (homotopyId (lines y) (project y) (evaluate y)) := by
  have h := Judges.here (Γ:=Γ) (a:=(Product X).fn y)
  rw [wk_fn] at h
  refine .lam (linesTyped hy) ?_
  simp only [wk_subst,sub_project,sub_evaluate]
  rw [← wk_subst y]
  exact linePathTyped (hy.wk _) h

theorem lineRightTyped : Judges Γ (lineRight y) (homotopyId (I.fn y) (evaluate y) (project y)) := by
  have h := Judges.here (Γ:=Γ) (a:=I.fn y)
  rw [wk_fn] at h
  refine .lam (arrowsTyped hy) ?_
  simp only [wk_subst,sub_evaluate,sub_project]
  rw [← wk_subst y]
  exact lineEta (hy.wk _) h

theorem pointLeftTyped : Judges Γ (pointLeft y) (homotopyId (maps y) (constant y) (atCenter y)) := by
  have h := Judges.here (Γ:=Γ) (a:=X.fn y)
  rw [wk_fn] at h
  refine .lam (mapsTyped hy) ?_
  simp only [wk_subst,sub_constant,sub_atCenter]
  rw [← wk_subst y]
  exact pointPathTyped (hy.wk _) h

theorem pointRightTyped : Judges Γ (pointRight y) (homotopyId y (atCenter y) (constant y)) := by
  refine .lam hy ?_
  simp only [wk_subst,sub_atCenter,sub_constant]
  rw [← wk_subst y]
  exact pointRefl (hy.wk _) .here

def restrictProof (y : Expr) :=
  QuasiInverse.isEquiv 1 1 (lines y) (I.fn y) (evaluate y) (project y) (lineLeft y) (lineRight y)
def projectProof (y : Expr) :=
  QuasiInverse.isEquiv 1 1 (I.fn y) (lines y) (project y) (evaluate y) (lineRight y) (lineLeft y)
def centerProof (y : Expr) :=
  QuasiInverse.isEquiv 1 1 (maps y) y (atCenter y) (constant y) (pointLeft y) (pointRight y)
def constantProof (y : Expr) :=
  QuasiInverse.isEquiv 1 1 y (maps y) (constant y) (atCenter y) (pointRight y) (pointLeft y)

theorem restrictEquiv : Judges Γ (restrictProof y) (invertible (lines y) (I.fn y) (evaluate y)) :=
  QuasiInverse.isEquivTyped (linesTyped hy) (arrowsTyped hy)
    (evaluateTyped hy) (projectTyped hy) (lineLeftTyped hy) (lineRightTyped hy)
theorem projectEquiv : Judges Γ (projectProof y) (invertible (I.fn y) (lines y) (project y)) :=
  QuasiInverse.isEquivTyped (arrowsTyped hy) (linesTyped hy)
    (projectTyped hy) (evaluateTyped hy) (lineRightTyped hy) (lineLeftTyped hy)
theorem centerEquiv : Judges Γ (centerProof y) (invertible (maps y) y (atCenter y)) :=
  QuasiInverse.isEquivTyped (mapsTyped hy) hy
    (atCenterTyped hy) (constantTyped hy) (pointLeftTyped hy) (pointRightTyped hy)
theorem constantEquiv : Judges Γ (constantProof y) (invertible y (maps y) (constant y)) :=
  QuasiInverse.isEquivTyped hy (mapsTyped hy)
    (constantTyped hy) (atCenterTyped hy) (pointRightTyped hy) (pointLeftTyped hy)

def lineEquivalence (y : Expr) :=
  Expr.pack (equivType (lines y) (I.fn y)) (evaluate y) (restrictProof y)
def pointEquivalence (y : Expr) :=
  Expr.pack (equivType (maps y) y) (atCenter y) (centerProof y)
theorem lineEquivalenceTyped :
    Judges Γ (lineEquivalence y) (equivType (lines y) (I.fn y)) :=
  packEquiv (linesTyped hy) (arrowsTyped hy) (evaluateTyped hy) (restrictEquiv hy)
theorem pointEquivalenceTyped :
    Judges Γ (pointEquivalence y) (equivType (maps y) y) :=
  packEquiv (mapsTyped hy) hy (atCenterTyped hy) (centerEquiv hy)

end RSTT.FlatParameters.Derivation.Diagram38.Interval
