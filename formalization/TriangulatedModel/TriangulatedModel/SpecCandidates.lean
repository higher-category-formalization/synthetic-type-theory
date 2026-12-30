import TriangulatedModel.SpecChange

/-!
# The parameter space of all possible counits

Over a pair of families A and Y, candidates can be written either
as Y to R A or as the interval power of Y to A. The isomorphism is
the actual slice transpose. Evaluating the generic candidate and
then specializing agrees with evaluating the specialized candidate.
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

namespace Crisp.Spec
open Universe.Split
variable {K L : SSet.{u}} {A B C : Fam K}

variable (n : ℕ) (Y A : Fam K)

abbrev candidates : Over K := (vertical Y).obj ((R n).obj A)

def counits : candidates n Y A ≅ (vertical ((P n).obj Y)).obj A :=
  (transpose n Y).app A

def universal : Lift n Y A (candidates n Y A).hom :=
  ((parameters Y).homEquiv (candidates n Y A) ((R n).obj A)).symm (𝟙 _)

variable {N M : SSet.{u}} (d : N ⟶ (candidates n Y A).left)

abbrev projection := d ≫ (candidates n Y A).hom

def comparison : Lift n Y A (projection n Y A d) :=
  (product Y).map (base.map (reindex (candidates n Y A).hom d)) ≫ universal n Y A

abbrev candidate : pull (projection n Y A d) Y ⟶ (R n).obj (pull (projection n Y A d) A) :=
  induced n Y A (projection n Y A d) (comparison n Y A d)

variable {q : L ⟶ K} (g : Lift n Y A q)

def choose : Over.mk q ⟶ candidates n Y A := (parameters Y).homEquiv _ _ g

theorem choose_counit :
    choose n Y A g ≫ (counits n Y A).hom =
      (parameters ((P n).obj Y)).homEquiv _ _ (action n Y A g) :=
  computes n Y A g

variable {j : M ⟶ N} {w : M ⟶ L}
    (e : j ≫ d = w ≫ (choose n Y A g).left)

def toChoice (e : j ≫ d = w ≫ (choose n Y A g).left) :
    Over.mk (j ≫ projection n Y A d) ⟶ Over.mk q :=
  Over.homMk w (by
    change w ≫ q = j ≫ d ≫ (candidates n Y A).hom
    rw [← Category.assoc,e,Category.assoc,Over.w]
    rfl)

theorem chosen (e : j ≫ d = w ≫ (choose n Y A g).left) :
    (product Y).map (base.map (reindex (projection n Y A d) j)) ≫ comparison n Y A d =
      (product Y).map (base.map (toChoice n Y A d g e)) ≫ g := by
  let t := reindex (projection n Y A d) j
  let p := reindex (candidates n Y A).hom d
  let z := toChoice n Y A d g e
  have k : t ≫ p = z ≫ choose n Y A g := Over.OverMorphism.ext e
  have r : ((parameters Y).homEquiv (Over.mk q) ((R n).obj A)).symm (choose n Y A g) = g :=
    ((parameters Y).homEquiv _ _).symm_apply_apply _
  let F := base ⋙ product Y
  change F.map t ≫ F.map p ≫ universal n Y A = F.map z ≫ g
  rw [← Category.assoc (F.map t),← F.map_comp,k,F.map_comp z,Category.assoc (F.map z)]
  refine congrArg (F.map z ≫ ·) ?_
  have a := (parameters Y).homEquiv_naturality_left_symm (choose n Y A g)
    (𝟙 (candidates n Y A))
  rw [Category.comp_id,r] at a
  exact a.symm

theorem candidate_local (e : j ≫ d = w ≫ (choose n Y A g).left) (h : Good (A := Y) g) :
    Local j (candidate n Y A d) := by
  apply specializes n Y A _ j
  rw [chosen n Y A d g e]
  exact h.reindex _

end Crisp.Spec
end RSTT.Triangulated
