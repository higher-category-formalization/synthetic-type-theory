import Foundation.RSTT.Simplicial.Simplex

/-!
# The displayed shapes in dimensions one and two

These predicates retain the abbreviated formulas in RS §3.2 and §5.1.
In particular, there is no implicit t ≤ s conjunct in the horn.
-/
namespace RSTT.Simplicial

def boundary₁ : Shape interval :=
  ⟨.disj (.eq zero (.var 0)) (.eq (.var 0) one),
   .disj (.eq typedZero (.var 0)) (.eq (.var 0) typedOne)⟩

namespace Square

abbrev ctx := CubeCtx.single (power 2)
abbrev s : Point sig 1 := .fst (.var 0)
abbrev t : Point sig 1 := .snd (.var 0)

theorem hs : Typed ctx s interval := .fst (.var 0)
theorem ht : Typed ctx t interval := .snd (.var 0)

end Square

open Square

/-- The three edges in the order displayed on p. 15. -/
def boundary₂ : Shape (power 2) :=
  ⟨.disj (.conj (.eq zero t) (le t s)) (.disj (.eq t s) (.conj (le t s) (.eq s one))),
   .disj (.conj (.eq typedZero ht) (leForm ht hs))
     (.disj (.eq ht hs) (.conj (leForm ht hs) (.eq hs typedOne)))⟩

/-- Λ²₁ as used for composition in §5.1. -/
def horn₂₁ : Shape (power 2) :=
  ⟨.disj (.eq s one) (.eq t zero), .disj (.eq hs typedOne) (.eq ht typedZero)⟩

def diagonal : Shape (power 2) := ⟨.eq t s, .eq ht hs⟩
def oppositeTriangle : Shape (power 2) := ⟨le s t, leForm hs ht⟩

end RSTT.Simplicial
