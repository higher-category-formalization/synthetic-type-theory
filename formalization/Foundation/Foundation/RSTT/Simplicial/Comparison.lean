import Foundation.RSTT.Shape.Operations
import Foundation.RSTT.Simplicial.Boundary
import Foundation.RSTT.Simplicial.LowDim
import Foundation.RSTT.Tope.Congruence

/-!
# Comparison with the small formulas of §§3.2 and 5.1

A comparison is a pair of inclusions. The printed shapes omit some
inequalities that follow from the strict interval laws. We supply those
inequalities before using the general boundary and horn constructions.
-/
namespace RSTT.Simplicial

open Shape

def boundary₁Same : Same theory boundary₁ (boundary 1) := by
  have hx : Typed (CubeCtx.single interval) (.var 0) interval := .var 0
  refine ⟨⟨.casesOr (.hyp .here boundary₁.form) ?_ ?_⟩, .fromUnionOf (A := face 1) ?_⟩
  · exact (faceInBoundary 1 1).proof.applyTo (.conj .truth (.hyp .here (.eq typedZero hx)))
  · exact (faceInBoundary 1 0).proof.applyTo (.conj .truth (.hyp .here (.eq hx typedOne)))
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨.inr (.eq typedZero hx) (.right (.hyp .here (face 1 0).form))⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨.inl (.right (.hyp .here (face 1 1).form)) (.eq hx typedOne)⟩
      | succ j => exact Fin.elim0 j

open Square

private def onRight {Φ : TopeCtx sig 1} (e : Deriv theory ctx Φ (.eq s one)) :
    Deriv theory ctx Φ (le t s) :=
  .relCongrRight (S := sig) () e.symm (upper ht)

private def onBottom {Φ : TopeCtx sig 1} (e : Deriv theory ctx Φ (.eq t zero)) :
    Deriv theory ctx Φ (le t s) :=
  .relCongrLeft (S := sig) () e.symm (lower hs)

def diagonalSame : Same theory diagonal (face 2 1) := by
  have e : Deriv theory ctx [diagonal.pred] (.eq t s) := .hyp .here diagonal.form
  exact ⟨⟨.conj (.relCongrRight (S := sig) () e (leRefl ht)) e⟩, ⟨.right (.hyp .here (face 2 1).form)⟩⟩

def horn₂₁Same : Same theory horn₂₁ (horn 2 1) := by
  refine ⟨⟨.casesOr (.hyp .here horn₂₁.form) ?_ ?_⟩, fromHorn ?_⟩
  · apply (faceInHorn 2 1 0 (by decide)).proof.applyTo
    exact .conj (onRight (.hyp .here (.eq hs typedOne))) (.hyp .here (.eq hs typedOne))
  · apply (faceInHorn 2 1 2 (by decide)).proof.applyTo
    exact .conj (onBottom (.hyp .here (.eq ht typedZero))) (.symm (.hyp .here (.eq ht typedZero)))
  · intro i ne
    cases i using Fin.cases with
    | zero => exact ⟨.inl (.right (.hyp .here (face 2 0).form)) (.eq ht typedZero)⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact False.elim (ne rfl)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact ⟨.inr (.eq hs typedOne) (.symm (.right (.hyp .here (face 2 2).form)))⟩
        | succ j => exact Fin.elim0 j

private def bottomEdge : Shape (power 2) :=
  ⟨.conj (.eq zero t) (le t s), .conj (.eq typedZero ht) (leForm ht hs)⟩

private def rightEdge : Shape (power 2) :=
  ⟨.conj (le t s) (.eq s one), .conj (leForm ht hs) (.eq hs typedOne)⟩

/-- The two outer edges include into the displayed three-edge formula. -/
def horn₂₁InBoundary₂ : Inclusion theory horn₂₁ boundary₂ := by
  refine ⟨.casesOr (.hyp .here horn₂₁.form) ?_ ?_⟩
  · have e : Deriv theory ctx [.eq s one, horn₂₁.pred] (.eq s one) :=
      .hyp .here (.eq hs typedOne)
    exact .inr bottomEdge.form (.inr diagonal.form (.conj (onRight e) e))
  · have e : Deriv theory ctx [.eq t zero, horn₂₁.pred] (.eq t zero) :=
      .hyp .here (.eq ht typedZero)
    exact .inl (.conj e.symm (onBottom e)) (diagonal.union rightEdge).form

/-- The decomposition of ∂Δ² in the proof of Theorem 5.5. -/
def boundary₂Decomposition : Same theory boundary₂ (horn₂₁.union diagonal) := by
  have left : Inclusion theory bottomEdge horn₂₁ :=
    ⟨.inr (.eq hs typedOne) (.symm (.left (.hyp .here bottomEdge.form)))⟩
  have right : Inclusion theory rightEdge horn₂₁ :=
    ⟨.inl (.right (.hyp .here rightEdge.form)) (.eq ht typedZero)⟩
  have d : Inclusion theory diagonal boundary₂ :=
    (Inclusion.unionLeft diagonal rightEdge).trans (.unionRight bottomEdge _)
  change Same theory (bottomEdge.union (diagonal.union rightEdge)) _
  exact ⟨.fromUnion (left.trans (.unionLeft _ _))
    (.fromUnion (.unionRight _ _) (right.trans (.unionLeft _ _))),
    .fromUnion horn₂₁InBoundary₂ d⟩

def boundary₂Same : Same theory boundary₂ (boundary 2) :=
  boundary₂Decomposition.trans ((horn₂₁Same.union diagonalSame).trans (restoreFace 2 1))

def boundary₂InSimplex : Inclusion theory boundary₂ (simplex 2) :=
  boundary₂Same.forward.trans (boundaryInSimplex 2)

def horn₂₁InSimplex : Inclusion theory horn₂₁ (simplex 2) :=
  horn₂₁InBoundary₂.trans boundary₂InSimplex

end RSTT.Simplicial
