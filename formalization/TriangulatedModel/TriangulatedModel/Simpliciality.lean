import TriangulatedModel.OrderCuts
import TriangulatedModel.ReflectionLaw

/-!
# Characterization of homotopical simplicial reflection

For an injectively fibrant type the comparability test of LICS
Proposition 1 holds exactly when its derived reflection unit is a
weak equivalence. Restriction to chains detects maps between such
types. The comparison uses all vertical homotopies.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


open MonoidalCategory MonoidalClosed

namespace Simplicial

open Classical in
def region {α : Type} [PartialOrder α] (a : α) : α →o Fin 2 where
  toFun x := if a ≤ x then 1 else 0
  monotone' := by
    intro x y h
    dsimp only
    by_cases e : a ≤ x
    · rw [ite_eq_left e,ite_eq_left (e.trans h)]
    · rw [ite_eq_right e]
      split <;> decide

theorem separates {α : Type} [PartialOrder α] {a b : α} (h : ¬ b ≤ a) :
    ¬region a a ≤ region b a := by
  simp [region,h]

variable {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (hx : IsSimp X) (hy : IsSimp Y)
    (h : ∀ n, WeakEquivalence (f.app (op (Shape.chain ⦋n⦌))))

include hx hy h in
theorem finite (α : Type) [PartialOrder α] [Fintype α] :
    WeakEquivalence ((mapping (nerve α)).map f) := by
  classical
  by_cases e : ∀ x y : α, x ≤ y ∨ y ≤ x
  · exact chain f h α e
  push Not at e
  obtain ⟨a,b,n,m⟩ := e
  let i := region a
  let j := region b
  have l : ¬i a ≤ j a := separates m
  have r : ¬j b ≤ i b := separates n
  have := left_mono.{u} i j
  have := right_mono.{u} i j
  apply from_cover (covers i j) hx hy
  apply glue (union_pushout i j)
  · exact finite (Common i j)
  · exact finite (Piece i j)
  · exact finite (Piece j i)
termination_by Fintype.card α
decreasing_by
  · exact Fintype.card_subtype_lt (x := a) (fun e => l e.1)
  · exact Fintype.card_subtype_lt (x := a) l
  · exact Fintype.card_subtype_lt (x := b) r

include hx hy h in
theorem detect : WeakEquivalence f := by
  rw [weak_iff]
  intro P
  have w (Q : Shape) : Finite Q.points := by
    induction Q with
    | chain d => exact inferInstanceAs (Finite (Fin (d.len + 1)))
    | next Q ih => exact inferInstanceAs (Finite (Q.points × Fin 2))
  let _ : Fintype P.unop.points := Fintype.ofFinite _
  exact (Represent.weak P.unop _).mp (finite f hx hy h P.unop.points)

omit [IsFibrant Y] in
theorem criterion (R : Resolution X) : IsSimp X ↔ WeakEquivalence R.unit := by
  have := R.fibrant
  constructor
  · intro g
    exact detect R.unit g (embedded _) (fun n => simplex_stability R n)
  · intro w
    exact transfer R.unit (embedded _)

omit [IsFibrant X] [IsFibrant Y] in
theorem idempotent (R : Resolution X) (S : Resolution R.target) : WeakEquivalence S.unit := by
  have := R.fibrant
  exact (criterion S).mp (embedded _)

/- The actual simplicial reflection passes the test and retains all
vertical mappings out of each finite simplex. -/
omit [IsFibrant X] in
theorem simplex (R : Resolution X) (n : ℕ) :
    IsSimp R.target ∧ WeakEquivalence ((mapping (represent (Shape.chain ⦋n⦌))).map R.unit) :=
  ⟨embedded _, simplex_maps R n⟩

end Simplicial
end RSTT.Triangulated
