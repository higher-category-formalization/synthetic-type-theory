import Foundation.RSTT.Simplicial.Duality
import Foundation.RSTT.Simplicial.LowDim
import Foundation.RSTT.Tope.Congruence

/-!
# Duality on shapes

RS v5, Remark 3.1. Duality preserves the direction of shape inclusions.
On the square it exchanges the two triangles of §3.2. Swapping the
coordinates afterwards puts the dual triangle and its inner horn back
in the orientation used for composition in §5.1.
-/

namespace RSTT.Simplicial.Dual

open Shape

variable {I J : Cube sig} {A B : Shape I}

def shape (A : Shape I) : Shape I := ⟨tope A.pred, form A.form⟩

private theorem shape_eq (h : A.pred = B.pred) : A = B := by
  cases A
  cases B
  cases h
  rfl

@[simp] theorem shape_twice (A : Shape I) : shape (shape A) = A :=
  shape_eq (tope_twice A.pred)

def inclusion (d : Inclusion theory A B) : Inclusion theory (shape A) (shape B) :=
  ⟨deriv d.proof⟩

def same (d : Same theory A B) : Same theory (shape A) (shape B) :=
  ⟨inclusion d.forward, inclusion d.backward⟩

theorem shape_atPoint {n : Nat} (A : Shape I) (x : Point sig n) :
    tope (A.atPoint x) = (shape A).atPoint (point x) :=
  tope_subst A.pred (fun _ => x)

theorem shape_preimage (A : Shape I) {x : Point sig 1} (hx : Typed (CubeCtx.single J) x I) :
    shape (A.preimage hx) = (shape A).preimage (typed hx) :=
  shape_eq (shape_atPoint A x)

theorem shape_inter (A B : Shape I) : shape (A.inter B) = (shape A).inter (shape B) := rfl
theorem shape_union (A B : Shape I) : shape (A.union B) = (shape A).union (shape B) := rfl

theorem shape_product (A : Shape I) (B : Shape J) :
    shape (A.product B) = (shape A).product (shape B) := by
  unfold Shape.product
  rw [shape_inter, shape_preimage, shape_preimage] <;> rfl

@[simp] theorem shape_simplex_two : shape (simplex 2) = oppositeTriangle := rfl
@[simp] theorem shape_oppositeTriangle : shape oppositeTriangle = simplex 2 := rfl
@[simp] theorem shape_diagonal : shape diagonal = diagonal := rfl

/-- Swapping the endpoints reverses each displayed equality in ∂Δ¹.
Applying duality a second time supplies the converse inclusion. -/
def endpoints : Same theory (shape boundary₁) boundary₁ := by
  have hx : Typed (CubeCtx.single interval) (.var 0) interval := .var 0
  have d : Inclusion theory (shape boundary₁) boundary₁ := by
    refine ⟨.casesOr (.hyp .here (shape boundary₁).form) ?_ ?_⟩
    · exact .inr (.eq typedZero hx) (.symm (.hyp .here (.eq typedOne hx)))
    · exact .inl (.symm (.hyp .here (.eq hx typedZero))) (.eq hx typedOne)
  refine ⟨d, ?_⟩
  simpa only [shape_twice] using inclusion d

open Square

theorem typedSwap : Typed ctx (.pair t s) (power 2) := .pair ht hs

/-- Reverse order and then exchange the two coordinates. -/
def reverseSquare (A : Shape (power 2)) : Shape (power 2) :=
  (shape A).preimage typedSwap

def triangle : Same theory (reverseSquare (simplex 2)) (simplex 2) where
  forward := ⟨.relCongr (S := sig) () (.betaFst ht hs) (.betaSnd ht hs)
    (.hyp .here (reverseSquare (simplex 2)).form)⟩
  backward := ⟨.relCongr (S := sig) () (.symm (.betaFst ht hs)) (.symm (.betaSnd ht hs))
    (.hyp .here (simplex 2).form)⟩

/-- The two outer edges of Λ²₁ exchange places. Both directions use the
projection equations of Figure 2 in the object theory. -/
def innerHorn : Same theory (reverseSquare horn₂₁) horn₂₁ := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · refine .casesOr (p := .eq (.fst (.pair t s)) zero) (q := .eq (.snd (.pair t s)) one)
      (.hyp .here (reverseSquare horn₂₁).form) ?_ ?_
    · exact .inr (.eq hs typedOne)
        (.trans (.symm (.betaFst ht hs)) (.hyp .here (.eq (.fst typedSwap) typedZero)))
    · exact .inl (.trans (.symm (.betaSnd ht hs)) (.hyp .here (.eq (.snd typedSwap) typedOne)))
        (.eq ht typedZero)
  · refine .casesOr (p := .eq s one) (q := .eq t zero) (.hyp .here horn₂₁.form) ?_ ?_
    · exact .inr (.eq (.fst typedSwap) typedZero)
        (.trans (.betaSnd ht hs) (.hyp .here (.eq hs typedOne)))
    · exact .inl (.trans (.betaFst ht hs) (.hyp .here (.eq ht typedZero)))
        (.eq (.snd typedSwap) typedOne)

end RSTT.Simplicial.Dual
