import Foundation.RSTT.Simplicial.LowDim
import Foundation.RSTT.Tope.Congruence

/-!
# Two triangles in the square

RS v5, §3.2, p. 16. Totality covers the square by two triangles, and
antisymmetry identifies their overlap. These are statements about shapes.
Gluing terms on this cover also requires the ordinary layer.
-/
namespace RSTT.Simplicial.Square

def cover : Shape.Same theory ((simplex 1).product (simplex 1))
    ((simplex 2).union oppositeTriangle) :=
  ⟨⟨leTotal ht hs⟩, ⟨.conj .truth .truth⟩⟩

def overlap : Shape.Same theory ((simplex 2).inter oppositeTriangle) diagonal := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · let d : Deriv theory ctx [.conj (le t s) (le s t)] (.conj (le t s) (le s t)) :=
      .hyp .here (.conj (leForm ht hs) (leForm hs ht))
    exact leAntisymm d.left d.right
  · let e : Deriv theory ctx [.eq t s] (.eq t s) := .hyp .here diagonal.form
    have a := Deriv.relCongrRight (S := sig) () e (leRefl ht)
    have b := Deriv.relCongrLeft (S := sig) () e (leRefl ht)
    exact .conj a b

private abbrev x : Point sig 1 := .var 0
private theorem hx : Typed (CubeCtx.single interval) x interval := .var 0

theorem typedDiagonal : Typed (CubeCtx.single interval) (.pair x x) (power 2) :=
  .pair hx hx

/-- The diagonal meets the two outer edges of Λ²₁ at their endpoints.
The two projection equations below use Figure 2's β rules. -/
def hornOnDiagonal : Shape.Same theory (horn₂₁.preimage typedDiagonal) boundary₁ := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · refine .casesOr (p := .eq (.fst (.pair x x)) one) (q := .eq (.snd (.pair x x)) zero)
      (.hyp .here (horn₂₁.preimage typedDiagonal).form) ?_ ?_
    · exact .inr (.eq typedZero hx)
        (.trans (.symm (.betaFst hx hx)) (.hyp .here (.eq (.fst typedDiagonal) typedOne)))
    · exact .inl
        (.trans (.symm (.hyp .here (.eq (.snd typedDiagonal) typedZero))) (.betaSnd hx hx))
        (.eq hx typedOne)
  · refine .casesOr (p := .eq zero x) (q := .eq x one) (.hyp .here boundary₁.form) ?_ ?_
    · exact .inr (.eq (.fst typedDiagonal) typedOne)
        (.trans (.betaSnd hx hx) (.symm (.hyp .here (.eq typedZero hx))))
    · exact .inl (.trans (.betaFst hx hx) (.hyp .here (.eq hx typedOne)))
        (.eq (.snd typedDiagonal) typedZero)

end RSTT.Simplicial.Square
