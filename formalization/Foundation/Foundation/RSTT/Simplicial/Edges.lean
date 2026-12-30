import Foundation.RSTT.Simplicial.Comparison
import Foundation.RSTT.Simplicial.Square

/-!
# Edges and degeneracies of the triangle

The projections in RS v5, Remark 3.3, p. 15 define maps Δ² → Δ¹.
We check their sections and the three cofaces Δ¹ → Δ² at the level
of points and topes, before forming any extension types.
-/
namespace RSTT.Simplicial.Edges

open Shape Square

abbrev u : Point sig 1 := .var 0
abbrev bottom : Point sig 1 := .pair u zero
abbrev right : Point sig 1 := .pair one u

private theorem hu : Typed (CubeCtx.single interval) u interval := .var 0

theorem typedBottom : Typed (CubeCtx.single interval) bottom (power 2) := .pair hu typedZero
theorem typedRight : Typed (CubeCtx.single interval) right (power 2) := .pair typedOne hu

def projectFirst : Inclusion theory (simplex 2) ((simplex 1).preimage hs) := ⟨.truth⟩
def projectSecond : Inclusion theory (simplex 2) ((simplex 1).preimage ht) := ⟨.truth⟩

/-- The first projection retracts the bottom edge. -/
def firstAfterBottom : Deriv theory (CubeCtx.single interval) [(simplex 1).pred]
    (.eq (s.subst (fun _ => bottom)) u) :=
  .betaFst hu typedZero

/-- The second projection retracts the right edge. -/
def secondAfterRight : Deriv theory (CubeCtx.single interval) [(simplex 1).pred]
    (.eq (t.subst (fun _ => right)) u) :=
  .betaSnd typedOne hu

def bottomFace : Inclusion theory (simplex 1) ((face 2 2).preimage typedBottom) := by
  have e : Deriv theory (CubeCtx.single interval) [(simplex 1).pred] (.eq bottom.snd zero) :=
    .betaSnd hu typedZero
  exact ⟨.conj (.relCongr (S := sig) () e.symm firstAfterBottom.symm (lower hu)) e.symm⟩

def diagonalFace : Inclusion theory (simplex 1) ((face 2 1).preimage typedDiagonal) := by
  have d : Inclusion theory (simplex 1) (diagonal.preimage typedDiagonal) :=
    ⟨.trans (.betaSnd hu hu) (.symm (.betaFst hu hu))⟩
  exact d.trans (diagonalSame.forward.preimage typedDiagonal)

def rightFace : Inclusion theory (simplex 1) ((face 2 0).preimage typedRight) := by
  have e : Deriv theory (CubeCtx.single interval) [(simplex 1).pred] (.eq right.fst one) :=
    .betaFst typedOne hu
  exact ⟨.conj (.relCongr (S := sig) () secondAfterRight.symm e.symm (upper hu)) e⟩

-- The two outer edges land in the abbreviated horn of §5.1.
def bottomInHorn : Inclusion theory (simplex 1) (horn₂₁.preimage typedBottom) :=
  bottomFace.trans (((faceInHorn 2 1 2 (by decide)).trans horn₂₁Same.backward).preimage typedBottom)

def rightInHorn : Inclusion theory (simplex 1) (horn₂₁.preimage typedRight) :=
  rightFace.trans (((faceInHorn 2 1 0 (by decide)).trans horn₂₁Same.backward).preimage typedRight)

end RSTT.Simplicial.Edges
