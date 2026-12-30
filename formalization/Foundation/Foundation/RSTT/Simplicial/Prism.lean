import Foundation.RSTT.Simplicial.Simplex
import Foundation.RSTT.Tope.Congruence

/-!
# The triangular prism

RS v5, §3.2, p. 17, before Proposition 3.7. In the ambient cube with
coordinates ⟨⟨t₁, t₂⟩, t₃⟩, insert t₃ into the chain t₂ ≤ t₁. The three
positions describe a cover. An equality describes each adjacent overlap.
These are statements about shape inclusions alone.
-/

namespace RSTT.Simplicial.Prism

abbrev t₁ : Point sig 1 := .fst (.fst (.var 0))
abbrev t₂ : Point sig 1 := .snd (.fst (.var 0))
abbrev t₃ : Point sig 1 := .snd (.var 0)

private abbrev ctx := CubeCtx.single (power 3)
private theorem ht : Typed ctx (.var 0) (power 3) := .var 0
private theorem ht₁ : Typed ctx t₁ interval := ht.fst.fst
private theorem ht₂ : Typed ctx t₂ interval := ht.fst.snd
private theorem ht₃ : Typed ctx t₃ interval := ht.snd

/-- The first piece is `simplex 3`. The middle piece places t₃ between t₂ and t₁. -/
def middle : Shape (power 3) :=
  ⟨.conj (le t₂ t₃) (le t₃ t₁), .conj (leForm ht₂ ht₃) (leForm ht₃ ht₁)⟩

def last : Shape (power 3) :=
  ⟨.conj (le t₂ t₁) (le t₁ t₃), .conj (leForm ht₂ ht₁) (leForm ht₁ ht₃)⟩

private def hyp (A : Shape (power 3)) : Deriv theory ctx [A.pred] A.pred :=
  .hyp .here A.form

/-- Compare t₃ with t₂ first. Only the second branch needs a comparison with t₁. -/
def cover : Shape.Same theory ((simplex 2).product (simplex 1))
    ((simplex 3).union (middle.union last)) where
  forward := by
    have h := (hyp ((simplex 2).product (simplex 1))).left
    refine ⟨.casesOr (leTotal ht₃ ht₂) ?_ ?_⟩
    · exact .inl (.conj (.hyp .here (leForm ht₃ ht₂)) (h.weaken _)) (middle.union last).form
    · refine .inr (simplex 3).form (.casesOr (leTotal ht₃ ht₁) ?_ ?_)
      · exact .inl (.conj (.hyp (.there .here) (leForm ht₂ ht₃))
          (.hyp .here (leForm ht₃ ht₁))) last.form
      · exact .inr middle.form (.conj ((h.weaken _).weaken _) (.hyp .here (leForm ht₁ ht₃)))
  backward := by
    have a := hyp (simplex 3)
    have b := hyp middle
    have c := hyp last
    exact .fromUnion ⟨.conj a.right .truth⟩
      (.fromUnion ⟨.conj (leTrans b.left b.right) .truth⟩ ⟨.conj c.left .truth⟩)

def firstFace : Shape (power 3) :=
  ⟨.conj (.eq t₃ t₂) (le t₂ t₁), .conj (.eq ht₃ ht₂) (leForm ht₂ ht₁)⟩

def secondFace : Shape (power 3) :=
  ⟨.conj (le t₂ t₃) (.eq t₃ t₁), .conj (leForm ht₂ ht₃) (.eq ht₃ ht₁)⟩

/-- The first and middle simplices meet along t₃ ≡ t₂ ≤ t₁. -/
def firstOverlap : Shape.Same theory ((simplex 3).inter middle) firstFace where
  forward := by
    have h := hyp ((simplex 3).inter middle)
    exact ⟨.conj (leAntisymm h.left.left h.right.left) h.left.right⟩
  backward := by
    have h := hyp firstFace
    have a := Deriv.relCongrRight () h.left (leRefl ht₃)
    have b := Deriv.relCongrLeft () h.left (leRefl ht₃)
    exact ⟨.conj (.conj a h.right) (.conj b (leTrans a h.right))⟩

/-- The middle and last simplices meet along t₂ ≤ t₃ ≡ t₁. -/
def secondOverlap : Shape.Same theory (middle.inter last) secondFace where
  forward := by
    have h := hyp (middle.inter last)
    exact ⟨.conj h.left.left (leAntisymm h.left.right h.right.right)⟩
  backward := by
    have h := hyp secondFace
    have a := Deriv.relCongrRight () h.right (leRefl ht₃)
    have b := Deriv.relCongrLeft () h.right (leRefl ht₃)
    exact ⟨.conj (.conj h.left a) (.conj (leTrans h.left a) b)⟩

end RSTT.Simplicial.Prism
