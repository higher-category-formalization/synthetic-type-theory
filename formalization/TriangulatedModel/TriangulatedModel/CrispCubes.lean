import TriangulatedModel.CrispRows

/-!
# Axiom 6 after arbitrary ordinary substitution

After comparing the two boxes in a row, the postcomposition test
at Q measures the pulled-back component at Q. It suffices to use
this implication on the diagonal. The converse uses the maps from
one row of the ordinary parameter to any other.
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

namespace Crisp.Tests
open Universe.Split
variable {K : SSet.{u}}

variable {Γ : Cubes.{u}} {A B : Fam K} (f : A ⟶ B) (x : Γ ⟶ constant.obj K)
    {L : SSet.{u}} (α : L ⟶ K) (Q : Shape)

def labels (Q : Shape) : Sets.{u} where
  obj j := ULift.{u} (j.unop ⟶ Q)
  map f := ↾fun x => ⟨f.unop ≫ x.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem shape_square_terminal :
    IsPullback (CartesianMonoidalCategory.fst (represent Q) (constant.obj K)) (shape Q K).hom
      (terminal.from (represent Q)) (terminal.from (constant.obj K)) :=
  Simplicial.Test.product.flip

theorem shape_fib : Fibration (shape Q K).hom := by
  have : IsFibrant (represent.{u} Q) := vertical_fibrant (labels Q)
  exact (fibration_iff _).mpr ((fibrations _).of_isPullback (shape_square_terminal Q)
    (mem_fibrations _))

theorem test_fib [Fibration A.hom] : Fibration (test Q A).hom := by
  have := shape_fib (K := K) Q
  exact maps_fib _ _

theorem test_code {L : SSet.{u+1}} (D : Fam L) (h : Universe.HasCode D.hom) :
    Universe.HasCode (test Q D).hom := by
  have s : Universe.CellSmall (represent.{u+1} Q) := by
    intro j d
    change Small.{u} (ULift.{u+1} (j.unop ⟶ Q))
    infer_instance
  have t : Universe.HasCode (shape Q L).hom := (Universe.recognized _).mpr
    ⟨Universe.small_pullback (shape_square_terminal Q) (Universe.small_of_cells _ s),shape_fib Q⟩
  exact maps_code _ _ t h

theorem row_comp {C : Fam K} (g : B ⟶ C) :
    row (f ≫ g) α Q = row f α Q ≫ row g α Q :=
  (evaluate Q ⋙ over α).map_comp _ _

theorem row_weak (S : Replacement A) (h : Universe.RowFib A.hom) :
    WeakEquivalence (row S.i α Q) := by
  have : Fibration ((evaluate Q).obj A).hom := h (op Q)
  have : Fibration ((evaluate Q).obj S.q).hom := row_q S (op Q)
  have : WeakEquivalence ((evaluate Q).map S.i).left := (weak_iff _).mp S.weak (op Q)
  exact over_weak α _

theorem row_extension (S : Replacement A) (T : Replacement B)
    (hA : Universe.RowFib A.hom) (hB : Universe.RowFib B.hom)
    {g : S.q ⟶ T.q} (e : S.i ≫ g = f ≫ T.i) :
    WeakEquivalence (row g α Q) ↔ WeakEquivalence (row f α Q) := by
  have := row_weak α Q S hA
  have := row_weak α Q T hB
  rw [← weakEquivalence_precomp_iff (row S.i α Q),← row_comp,e,row_comp,weakEquivalence_postcomp_iff]

theorem row_test (W : Shape) :
    WeakEquivalence (row (boxed (post Q f)) α W) ↔ WeakEquivalence (row f α Q) := by
  let i := Functor.isoWhiskerRight (comparison Q (K := K)) (over α)
  have w := i.hom.naturality f
  change WeakEquivalence ((vertical (shape Q K) ⋙ over α).map f) ↔
    WeakEquivalence ((evaluate Q ⋙ over α).map f)
  rw [← weakEquivalence_postcomp_iff _ (i.hom.app B),w,weakEquivalence_precomp_iff]

variable [Fibration A.hom] [Fibration B.hom]

theorem row_detect (S : Box Q A) (T : Box Q B) (W : Shape) :
    WeakEquivalence (row (push (post Q f) S T) α W) ↔ WeakEquivalence (row f α Q) :=
  (row_extension _ α W S T
    (fun _ => Rows.component (test Q A).hom (test_fib Q) (op star))
    (fun _ => Rows.component (test Q B).hom (test_fib Q) (op star))
    (push_beta _ _ _)).trans (row_test f α Q W)

theorem at_cube :
    At f x ↔ ∀ n, WeakEquivalence (row f (x.app (op (Shape.cube n))) (Shape.cube n)) := by
  rw [At,Fibers.detects,cube_detection]
  exact forall_congr' fun n => row_eq f x (Shape.cube n)

theorem relative6
    (p : ∀ n, Box (Shape.cube n) A) (q : ∀ n, Box (Shape.cube n) B) :
    At f x ↔ ∀ n, At (push (post (Shape.cube n) f) (p n) (q n)) x := by
  constructor
  · intro h n
    apply (at_iff _ _).mpr
    intro W
    exact (row_detect f _ _ (p n) (q n) W).mpr (at_row f x _ h W)
  · intro h
    apply (at_cube f x).mpr
    intro n
    exact (row_detect f _ _ (p n) (q n) _).mp ((at_iff _ _).mp (h n) _)

end Crisp.Tests
end RSTT.Triangulated
