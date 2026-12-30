import TriangulatedModel.RelativeGlue

/-!
# Detecting simplicial families over arbitrary cubical contexts

Pullback along all comparability regions detects locality in the slice.
The finite subdivision works relative to the base and does not require
a fibrancy hypothesis on the context.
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

namespace Simplicial.Relative
open MonoidalCategory MonoidalClosed
variable {X Y B U V : Cubes.{u}} (k : U ⟶ V) (p : X ⟶ B)


def IsSimp (p : X ⟶ B) : Prop :=
  ∀ ⦃U V : Cubes.{u}⦄ (k : U ⟶ V) [Mono k] (i j : V ⟶ interval), Covers k i j →
    WeakEquivalence (test k p)

section
variable {p} {q : Y ⟶ B} {f : X ⟶ Y} (w : f ≫ q = p)
    [Fibration p] [Fibration q] (hx : IsSimp p) (hy : IsSimp q)
    (h : ∀ n, WeakEquivalence (f.app (op (Shape.chain ⦋n⦌))))

include w hx hy h in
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
  have := right_mono.{u} i j
  refine from_cover _ w ?_ (hx _ _ _ (covers i j)) (hy _ _ _ (covers i j))
  apply glue (union_pushout i j) w
  · exact finite (Common i j)
  · exact finite (Piece i j)
  · exact finite (Piece j i)
termination_by Fintype.card α
decreasing_by
  · exact Fintype.card_subtype_lt (x := a) (fun e => l e.1)
  · exact Fintype.card_subtype_lt (x := a) l
  · exact Fintype.card_subtype_lt (x := b) r

include w hx hy h in
theorem detect : WeakEquivalence f := by
  rw [weak_iff]
  intro P
  have t (Q : Shape) : Finite Q.points := by
    induction Q with
    | chain d => exact inferInstanceAs (Finite (Fin (d.len + 1)))
    | next Q ih => exact inferInstanceAs (Finite (Q.points × Fin 2))
  let _ : Fintype P.unop.points := Fintype.ofFinite _
  exact (Represent.weak P.unop _).mp (finite w hx hy h P.unop.points)
end

theorem image : IsSimp (Reflect.family p).hom := by
  intro U V i h a b c
  have := covers_iso c
  have := reflected i p
  infer_instance

variable [Fibration p]

theorem criterion : IsSimp p ↔ Reflect.Local p := by
  have := Reflect.relative p
  constructor
  · intro g
    refine detect (Reflect.unit_first p) g (image p) ?_
    intro n
    have := Reflect.relative_unit_iso p
    exact inferInstanceAs (WeakEquivalence ((restrict.map (Reflect.unit p).left).app (op ⦋n⦌)))
  · intro h U V i m a b c
    have : WeakEquivalence (Reflect.unit p).left := h
    exact transfer i (Reflect.unit_first p) (image p i a b c)

theorem along_iso [IsIso (restrict.map k)] (h : Reflect.Local p) :
    WeakEquivalence (test k p) := by
  have := Reflect.relative p
  have : WeakEquivalence (Reflect.unit p).left := h
  have := reflected k p
  exact transfer k (Reflect.unit_first p) (by infer_instance)

theorem all_monos [Mono k] [IsIso (restrict.map k)] (h : Reflect.Local p) :
    trivialFibrations _ (test k p) :=
  (mem_trivialFibrations_iff _).mpr ⟨fibration k p,along_iso k p h⟩

end Simplicial.Relative
end RSTT.Triangulated
