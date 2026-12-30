import Foundation.RSTT.Simplicial.Boundary
import Foundation.RSTT.Tope.Congruence
import Foundation.RSTT.Simplicial.LowDim

/-!
# The four cofaces from Δ² to Δ³

RS v5, §3.2, p. 15. Each tuple maps the triangle into the indicated
face of the tetrahedron. The inclusions compare shapes in the square
after pulling the face back along the tuple. Their order here follows
the display in the paper, from face 3 to face 0.
-/
namespace RSTT.Simplicial.FaceMaps

open Square

abbrev triple (x y z : Point sig 1) : Point sig 1 := .pair (.pair x y) z

variable {x y z : Point sig 1}

theorem typedTriple (hx : Typed ctx x interval) (hy : Typed ctx y interval)
    (hz : Typed ctx z interval) : Typed ctx (triple x y z) (power 3) :=
  .pair (.pair hx hy) hz

private abbrev OnTriangle := Deriv theory ctx [(simplex 2).pred]

private def ts : OnTriangle (le t s) := .hyp .here (simplex 2).form

section
variable (hx : Typed ctx x interval) (hy : Typed ctx y interval) (hz : Typed ctx z interval)

-- The first two projections each cross an outer pair before the inner β rule applies.
private def firstBeta : OnTriangle (.eq (triple x y z).fst.fst x) :=
  .trans (.fstCongr (.fst (typedTriple hx hy hz)) (.betaFst (.pair hx hy) hz))
    (.betaFst hx hy)

private def middleBeta : OnTriangle (.eq (triple x y z).fst.snd y) :=
  .trans (.sndCongr (.fst (typedTriple hx hy hz)) (.betaFst (.pair hx hy) hz))
    (.betaSnd hx hy)

private def lastBeta : OnTriangle (.eq (triple x y z).snd z) :=
  .betaSnd (.pair hx hy) hz

private def chain (zy : OnTriangle (le z y)) (yx : OnTriangle (le y x)) :
    OnTriangle (ordered 3 (triple x y z)) :=
  .conj (Deriv.relCongr (S := sig) () (lastBeta hx hy hz).symm (middleBeta hx hy hz).symm zy)
    (Deriv.relCongr (S := sig) () (middleBeta hx hy hz).symm (firstBeta hx hy hz).symm yx)

end

/-- (s,t,0) satisfies 0 ≡ t₃. -/
def insertZero : Shape.Inclusion theory (simplex 2)
    ((face 3 3).preimage (typedTriple hs ht typedZero)) :=
  ⟨.conj (chain hs ht typedZero (lower ht) ts) (lastBeta hs ht typedZero).symm⟩

/-- (s,t,t) satisfies t₃ ≡ t₂. -/
def repeatSecond : Shape.Inclusion theory (simplex 2)
    ((face 3 2).preimage (typedTriple hs ht ht)) :=
  ⟨.conj (chain hs ht ht (leRefl ht) ts)
    (.trans (lastBeta hs ht ht) (middleBeta hs ht ht).symm)⟩

/-- (s,s,t) satisfies t₂ ≡ t₁. -/
def repeatFirst : Shape.Inclusion theory (simplex 2)
    ((face 3 1).preimage (typedTriple hs hs ht)) :=
  ⟨.conj (chain hs hs ht ts (leRefl hs))
    (.trans (middleBeta hs hs ht) (firstBeta hs hs ht).symm)⟩

/-- (1,s,t) satisfies t₁ ≡ 1. -/
def insertOne : Shape.Inclusion theory (simplex 2)
    ((face 3 0).preimage (typedTriple typedOne hs ht)) :=
  ⟨.conj (chain typedOne hs ht ts (upper hs)) (firstBeta typedOne hs ht)⟩

end RSTT.Simplicial.FaceMaps
