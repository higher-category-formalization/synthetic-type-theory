import FlatParameters.PromotionUniversal

/-! Expose the two restrictions already proved for the operation on segments. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

def criterion := system all fun i b m v r h d => all (liftData i m d) fun t =>
  all (arr (sideType i b d) (U 0)) fun q =>
  arr (propAt i b d q) (arr (only i b d q)
    (arr (markedAt i b v d t) (arr (belongs i b v d t q)
    (arr (two (six encode i b m v r h) d t) (arr (reconstruct i b m v r h d t q)
    (universal i b m v r h d q))))))

theorem criterionTyped : Every .empty (criterion 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem adapter : Conv (solveType 0) (criterion 0) := by
  iterate 11 apply Conv.bind (.refl _)
  refine Conv.bind ?_ (.bind (.refl _) (.bind ?_ (.refl _)))
  · apply Conv.bind (.refl _)
    exact Conv.two (.trans .beta .beta) (.refl _)
  · exact ((conversion _ _ 60).get (by decide +kernel)).down

theorem viaSegments (Γ : Env) : Judges Γ solveOp (criterion 0) :=
  (solveTyped Γ).conv (criterionTyped.closed 0 Γ) adapter

def onInterval (d t q : Form) :=
  arr (propAt I lo d q) (arr (only I lo d q)
    (arr (markedAt I lo low d t) (arr (belongs I lo low d t q)
    (arr (two bearing d t) (arr (reconstruct I lo meet low same uniq d t q)
    (universal I lo meet low same uniq d q))))))
def intervalCriterion := all (domain I) fun d => all (liftData I meet d) fun t =>
  all (arr (sideType I lo d) (U 0)) (onInterval d t)

theorem intervalTyped (Γ : Env) : Judges Γ (onTriangles solveOp) (intervalCriterion 0) :=
  ((((((viaSegments Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

end RSTT.FlatParameters.Derivation.Promotion.Extension
