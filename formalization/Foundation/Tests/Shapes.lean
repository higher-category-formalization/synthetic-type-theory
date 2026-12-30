import Foundation

/-! Regression checks for the coordinates and inclusions of RS §3.2. -/
namespace Tests.Shapes

open RSTT RSTT.Simplicial

private abbrev x : Point sig 1 := .var 0

example : simplex 0 = Shape.full (.unit : Cube sig) := rfl
example : simplex 1 = Shape.full interval := rfl
example : (simplex 2).pred = le x.snd x.fst := rfl
example : (simplex 3).pred =
    .conj (le x.snd x.fst.snd) (le x.fst.snd x.fst.fst) := rfl

-- Pin the order of the faces independently of the coordinate enumerator.
example : (face 3 0).pred = .conj (simplex 3).pred (.eq x.fst.fst one) := rfl
example : (face 3 1).pred = .conj (simplex 3).pred (.eq x.fst.snd x.fst.fst) := rfl
example : (face 3 2).pred = .conj (simplex 3).pred (.eq x.snd x.fst.snd) := rfl
example : (face 3 3).pred = .conj (simplex 3).pred (.eq zero x.snd) := rfl
example : (face 5 2).pred =
    .conj (simplex 5).pred (.eq x.fst.fst.snd x.fst.fst.fst.snd) := rfl

-- The vertex (1, 0) lies on face 0, hence in the inner horn and the boundary.
-- Projecting its first coordinate requires the equality tope of Figure 2.
private abbrev vertex : Point sig 0 := .pair one zero

example : Deriv theory CubeCtx.empty [] ((boundary 2).atPoint vertex) := by
  have hv : Typed CubeCtx.empty vertex (power 2) := .pair typedOne typedZero
  have e : Deriv theory CubeCtx.empty [] (.eq vertex.fst one) :=
    .betaFst typedOne typedZero
  have h : Deriv theory CubeCtx.empty [] (le vertex.snd vertex.fst) :=
    Deriv.relCongrRight (S := sig) () e.symm (upper (.snd hv))
  have d : Deriv theory CubeCtx.empty [] ((face 2 0).atPoint vertex) :=
    .conj h e
  exact ((faceInHorn 2 1 0 (by decide)).trans (hornInBoundary 2 1)).apply hv d

-- In dimension zero the augmented chain has just one comparison.
example : Deriv theory CubeCtx.empty [] (le zero one) := by
  have h : Deriv theory CubeCtx.empty [] ((simplex 0).atPoint .unit) := by
    refine simplexOfAdjacent 0 .unit ?_
    intro i
    cases i using Fin.cases with
    | zero => exact lower typedOne
    | succ j => exact Fin.elim0 j
  exact simplexAdjacent 0 (t := .unit) .unit h 0

-- Restrict at a projection, keeping the horn hypothesis in the sequent.
private abbrev ctx := CubeCtx.single (.prod (power 4) interval)
private abbrev y := x.fst
private abbrev p := (horn 4 2).atPoint y

example : Entails theory ctx [p] (.conj (le zero y.snd)
    (.conj (le y.fst.snd y.fst.fst.snd) (le y.fst.fst.fst one))) := by
  have hy : Typed ctx y (power 4) := .fst (.var 0)
  have hp : Form ctx p := (horn 4 2).atPoint_form hy
  have d : Deriv theory ctx [p] ((simplex 4).atPoint y) :=
    (hornInSimplex 4 2).apply hy (.hyp .here hp)
  let adj := simplexAdjacent 4 hy (simplexOfAdjacent 4 y (simplexAdjacent 4 hy d))
  exact ⟨⟨WF.single hp, .conj (adj 0) (.conj (adj 2) (adj 4))⟩⟩

end Tests.Shapes
