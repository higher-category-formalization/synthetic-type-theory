import FlatParameters.TriangleEdgeAction

/-! Identify the fixed-side restriction of a square with the test using the ordinary common-vertex action. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def testAt (test i b m v r h d q : Form) :=
  app (predicateAt test i b m v r h d q) (marked b m v r h d)

def goalAt (test i b m v r h d q : Form) :=
  arr (FixedHorn.onEvery i b m v r h d q)
    (testAt test i b m v r h (restrictSquare i m d) q)
def goal (test : Form) := system all fun i b m v r h d =>
  all (arr (Extension.sideType i b d) (U 0)) (goalAt test i b m v r h d)

def scope := Scope.empty.bind (probeType 0)
theorem goalChecked : Every scope.env (goal (free 0) 1) (.univ 1) := by
  have h := ((check (colimits 110) scope (embed (goal (free 0) 1)) (.univ 1)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h
theorem goalTyped (Γ : Env) : Judges Γ (goal probes 0) (.univ 1) := by
  have h : Rises 0 scope.env (Γ.bind (probeType 0)) := by
    apply Rises.snoc
    exact Rises.empty 0 Γ
  exact (goalChecked h).inst (probesChecked.closed 0 Γ)

def expanded := fixed (free 0) (free 1) (free 2) (free 3) (free 4)
  (restrictSquare (free 0) (free 2) (free 6)) (free 7)
  (plainMark (free 1) (free 2) (free 3) (free 4) (free 5) (free 6))
def original := FixedHorn.onEvery (free 0) (free 1) (free 2) (free 3) (free 4)
  (free 5) (free 6) (free 7)
theorem compatibleBeta : Conv (expanded 8) (original 8) := by
  exact ((conversion _ _ 145).get (by decide +kernel)).down

theorem transitionBeta : Conv (transition probes 0) (goal probes 0) := by
  iterate 8 apply Conv.bind (.refl _)
  refine Conv.bind ?_ ?_
  · refine Conv.trans ?_ compatibleBeta
    exact ((conversion _ _ 145).get (by decide +kernel)).down
  · apply Conv.two (.refl _)
    exact ((conversion _ _ 95).get (by decide +kernel)).down

theorem converted (Γ : Env) : Judges Γ (changeOp 0) (goal probes 0) :=
  (changeReady.closed 0 Γ).conv (goalTyped Γ) transitionBeta

end RSTT.FlatParameters.Derivation.Promotion.Triangular
