import Foundation.RSTT.Simplicial.Boundary
import Foundation.RSTT.Simplicial.Prism

/-!
# The two inner horns of the tetrahedron

RS v5, Proposition 5.21, pp. 29–30. The proof on p. 30 identifies the
second displayed tope as Λ³₂. It retains t₃ ≡ t₂ and omits t₂ ≡ t₁.
With faces indexed as in Proposition 5.9, this omits face 1. The first
line similarly omits face 2. We check the two displayed inclusions.
-/

namespace RSTT.Simplicial.Tetrahedron

open Shape
open Prism (t₁ t₂ t₃)

private abbrev ctx := CubeCtx.single (power 3)
private theorem ht : Typed ctx (.var 0) (power 3) := .var 0
private theorem ht₁ : Typed ctx t₁ interval := ht.fst.fst
private theorem ht₂ : Typed ctx t₂ interval := ht.fst.snd
private theorem ht₃ : Typed ctx t₃ interval := ht.snd

def bottom : Shape (power 3) :=
  ⟨.conj (.eq zero t₃) (simplex 3).pred, .conj (.eq typedZero ht₃) (simplex 3).form⟩

def top : Shape (power 3) :=
  ⟨.conj (simplex 3).pred (.eq t₁ one), .conj (simplex 3).form (.eq ht₁ typedOne)⟩

def equal₂₁ : Shape (power 3) :=
  ⟨.conj (le t₃ t₂) (.eq t₂ t₁), .conj (leForm ht₃ ht₂) (.eq ht₂ ht₁)⟩

/-- First display, with middle disjunct t₃ ≤ t₂ ≡ t₁. -/
def firstRow : Shape (power 3) := bottom.union (equal₂₁.union top)

/-- Second display, with middle disjunct t₃ ≡ t₂ ≤ t₁ as in the prism. -/
def secondRow : Shape (power 3) := bottom.union (Prism.firstFace.union top)

private def hyp (A : Shape (power 3)) : Deriv theory ctx [A.pred] A.pred :=
  .hyp .here A.form

private def bottomFace : Same theory (face 3 3) bottom where
  forward := ⟨.conj (hyp (face 3 3)).right (hyp (face 3 3)).left⟩
  backward := ⟨.conj (hyp bottom).right (hyp bottom).left⟩

/- The abbreviated internal faces each omit one inequality. Transporting
reflexivity along the adjacent equality recovers it. -/
private def face₂₁ : Same theory (face 3 1) equal₂₁ where
  forward := by
    have h := hyp (face 3 1)
    exact ⟨.conj h.left.left h.right⟩
  backward := by
    have h := hyp equal₂₁
    have e := Deriv.relCongrRight () h.right (leRefl ht₂)
    exact ⟨.conj (.conj h.left e) h.right⟩

private def face₃₂ : Same theory (face 3 2) Prism.firstFace where
  forward := by
    have h := hyp (face 3 2)
    exact ⟨.conj h.right h.left.right⟩
  backward := by
    have h := hyp Prism.firstFace
    have e := Deriv.relCongrRight () h.left (leRefl ht₃)
    exact ⟨.conj (.conj e h.right) h.left⟩

private theorem innerIndices : ∀ k j : Fin 4, ((k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1)) →
    (∀ i, i ≠ k → i ≠ 3 → i ≠ j → i = 0) ∧ 3 ≠ k ∧ j ≠ k ∧ 0 ≠ k := by
  decide

/-- Keep the two outer faces and the inner face j complementary to k. -/
private def assemble {k j : Fin 4} {M : Shape (power 3)}
    (pair : (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1)) (mid : Same theory (face 3 j) M) :
    Same theory (horn 3 k) (bottom.union (M.union top)) where
  forward := by
    apply fromHorn
    intro i hi
    by_cases lo : i = 3
    · subst i
      exact bottomFace.forward.trans (.unionLeft _ _)
    by_cases inner : i = j
    · subst i
      exact (mid.forward.trans (.unionLeft M top)).trans (.unionRight _ _)
    have up : i = 0 := (innerIndices k j pair).1 i hi lo inner
    subst i
    exact (Inclusion.unionRight M top).trans (.unionRight _ _)
  backward :=
    let h := (innerIndices k j pair).2
    .fromUnion (bottomFace.backward.trans (faceInHorn 3 k 3 h.1))
      (.fromUnion (mid.backward.trans (faceInHorn 3 k j h.2.1)) (faceInHorn 3 k 0 h.2.2))

def firstSame : Same theory (horn 3 2) firstRow := assemble (.inr ⟨rfl, rfl⟩) face₂₁
def secondSame : Same theory (horn 3 1) secondRow := assemble (.inl ⟨rfl, rfl⟩) face₃₂

def firstInSimplex : Inclusion theory firstRow (simplex 3) :=
  firstSame.backward.trans (hornInSimplex 3 2)

def secondInSimplex : Inclusion theory secondRow (simplex 3) :=
  secondSame.backward.trans (hornInSimplex 3 1)

end RSTT.Simplicial.Tetrahedron
