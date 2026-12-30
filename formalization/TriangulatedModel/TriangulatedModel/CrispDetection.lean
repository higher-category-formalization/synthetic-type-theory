import TriangulatedModel.CrispDiscrete

/-!
# Cube detection and reflection at simplices over flat variables

The map of a relative function type is applied before the two flat
replacements. Every extension along the first replacement is tested by
the corresponding value of the original arrow over K.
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

variable {A B : Fam K} (f : A ⟶ B)

abbrev boxed (f : A ⟶ B) : raw A ⟶ raw B := base.map (points.map f)

variable (S : Replacement (raw A)) (T : Replacement (raw B))

theorem extension : ∃ g : S.q ⟶ T.q, S.i ≫ g = boxed f ≫ T.i := by
  have := (cof_iff _).mpr S.mono
  have sq : CommSq (boxed f ≫ T.i).left S.i.left T.q.hom S.q.hom :=
    ⟨(Over.w _).trans (Over.w _).symm⟩
  exact ⟨Over.homMk sq.lift sq.fac_right,Over.OverMorphism.ext sq.fac_left⟩

def push := (extension f S T).choose

theorem push_beta : S.i ≫ push f S T = boxed f ≫ T.i := (extension f S T).choose_spec

theorem invariant {g : S.q ⟶ T.q} (e : S.i ≫ g = boxed f ≫ T.i) :
    Witness g ↔ WeakEquivalence (point.map f.left) := by
  have w : S.i.left ≫ g.left = RSTT.Triangulated.discrete.map f.left ≫ T.i.left :=
    congrArg (fun z => Over.Hom.left z) e
  rw [criterion,← weakEquivalence_precomp_iff S.i.left,w,weakEquivalence_postcomp_iff,flat_weak]

abbrev Box (Q : Shape) (A : Fam K) := Replacement (raw (test Q A))

theorem evaluated (Q : Shape) (S : Box Q A) (T : Box Q B) :
    Witness (push (post Q f) S T) ↔ WeakEquivalence (f.left.app (op Q)) :=
  (invariant _ _ _ (push_beta _ _ _)).trans (detects Q f)

theorem axiom6 [Fibration A.hom] [Fibration B.hom]
    (p : ∀ n, Box (Shape.cube n) A) (q : ∀ n, Box (Shape.cube n) B) :
    Witness f ↔ ∀ n, Witness (push (post (Shape.cube n) f) (p n) (q n)) := by
  rw [criterion,cube_detection]
  exact forall_congr' fun n => (evaluated f _ _ _).symm

variable (A)

abbrev reflect : Fam K := Reflect.family A.hom
abbrev unit : A ⟶ reflect A := Reflect.unit A.hom

theorem axiom7 (n : ℕ)
    (p : Box (Shape.chain ⦋n⦌) A) (q : Box (Shape.chain ⦋n⦌) (reflect A)) :
    Witness (push (post (Shape.chain ⦋n⦌) (unit A)) p q) := by
  apply (evaluated _ _ p q).mpr
  have := Reflect.relative_unit_iso A.hom
  exact inferInstanceAs (WeakEquivalence ((restrict.map (Reflect.unit A.hom).left).app (op ⦋n⦌)))

theorem relative7 (n : ℕ)
    (p : Box (Shape.chain ⦋n⦌) A) (q : Box (Shape.chain ⦋n⦌) (reflect A))
    {Γ : Cubes.{u}} (x : Γ ⟶ constant.obj K) :
    trivialFibrations _ (pullback.fst x (Fibers.proof
      (push (post (Shape.chain ⦋n⦌) (unit A)) p q))) :=
  stable (axiom7 A n p q) x

end Crisp.Tests
end RSTT.Triangulated
