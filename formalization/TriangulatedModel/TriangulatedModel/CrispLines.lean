import TriangulatedModel.CrispCubes

/-!
# Axiom 5 after arbitrary ordinary substitution

Apply the assumption on constant lines in a common simplicial
parameter at every cube. Composition along successive coordinates
gives the flat counit there. The parameter of the target cube can
then be chosen as that common parameter.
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

variable (A)

theorem row_line :
    WeakEquivalence (row (line A) α Q) ↔ WeakEquivalence (row (extend 1 A) α Q) := by
  have : IsIso (row (powerIso.hom.app A) α Q) := by unfold row; infer_instance
  rw [← line_eq,row_comp,weakEquivalence_postcomp_iff]

theorem step :
    row (forget A) α Q ≫ row (extend 1 A) α Q = row (forget A) α Q.next := by
  have e : (evaluate Q).map (forget A) ≫ (evaluate Q).map (extend 1 A) =
      (evaluate Q.next).map (forget A) := by
    apply Over.OverMorphism.ext
    change (RSTT.Triangulated.counit.app A.left).app (op Q) ≫ (constI A.left).app (op Q) =
      (RSTT.Triangulated.counit.app A.left).app (op Q.next)
    rw [counit_app,counit_app]
    change _ ≫ A.left.map (Shape.drop Q).op = _
    rw [← Functor.map_comp,collapse_eq]
  exact ((over α).map_comp _ _).symm.trans (congrArg (over α).map e)

theorem zero : WeakEquivalence (row (forget A) α (Shape.cube 0)) := by
  have w : (evaluate star).map (forget A) = 𝟙 ((evaluate star).obj A) := by
    apply Over.OverMorphism.ext
    change (RSTT.Triangulated.counit.app A.left).app (op star) = 𝟙 _
    rw [counit_app,terminal_point (collapse star) (𝟙 _),op_id,CategoryTheory.Functor.map_id]
    rfl
  change WeakEquivalence ((over α).map ((evaluate star).map (forget A)))
  rw [w]
  exact (congrArg (fun v => WeakEquivalence v) ((over α).map_id ((evaluate star).obj A))).mpr
    (inferInstanceAs (WeakEquivalence (𝟙 ((over α).obj ((evaluate star).obj A)))))

variable [Fibration A.hom]

theorem cube (h : At (line A) x) (W : Shape) (n : ℕ) :
    WeakEquivalence (row (forget A) (x.app (op W)) (Shape.cube n)) := by
  have := axis_fibration (K := K)
  have := maps_fib (axis K) A
  induction n with
  | zero => exact zero A (x.app (op W))
  | succ n ih =>
    have := (row_line A (x.app (op W)) (Shape.cube n)).mp (at_row (line A) x (Shape.cube n) h W)
    change WeakEquivalence (row (forget A) (x.app (op W)) (Shape.cube n).next)
    rw [← step A (x.app (op W)) (Shape.cube n)]
    infer_instance

theorem relative5 (S : Replacement (raw A)) {g : S.q ⟶ A}
    (e : S.i ≫ g = forget A) (h : At (line A) x) : At g x := by
  apply (at_cube g x).mpr
  intro n
  have := row_weak (x.app (op (Shape.cube n))) (Shape.cube n) S
    (fun _ => Rows.component _ (inferInstanceAs (Fibration A.hom)) (op star))
  rw [← weakEquivalence_precomp_iff (row S.i (x.app (op (Shape.cube n))) (Shape.cube n)),← row_comp,e]
  exact cube A x h (Shape.cube n) n

end Crisp.Tests
end RSTT.Triangulated
