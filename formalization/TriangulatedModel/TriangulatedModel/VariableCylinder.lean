import TriangulatedModel.VariablePath
import TriangulatedModel.BranchComparison

/-!
# Cylinder evaluation for an arbitrary gluing path

Apply the two fixed inclusions and the variable interval map.
At the distinguished parameter this recovers the canonical map
from the cylinder into its replacement.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}

namespace VariableGlue
open MonoidalCategory MonoidalClosed Section
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))
  {K L : Over B}

variable (e : K ⟶ paths f g Q)

theorem exists_map :
    ∃ m : pullback K.hom (rawSum f g).hom ⟶ Q.q.left,
      sub K (left f g) ≫ m = second K X ≫ (inl f g Q).left ∧
      sub K (right f g) ≫ m = second K Y ≫ (inr f g Q).left ∧
      tube f g K ≫ m = cylinder f g Q e := by
  apply triples
  · rw [endpoint,← Category.assoc,act_second,Category.assoc]
    rfl
  · rw [endpoint,← Category.assoc,act_second,Category.assoc]
    rfl

def map := (exists_map f g Q e).choose

theorem map_left : sub K (left f g) ≫ map f g Q e = second K X ≫ (inl f g Q).left :=
  (exists_map f g Q e).choose_spec.1
theorem map_right : sub K (right f g) ≫ map f g Q e = second K Y ≫ (inr f g Q).left :=
  (exists_map f g Q e).choose_spec.2.1
theorem map_tube : tube f g K ≫ map f g Q e = cylinder f g Q e :=
  (exists_map f g Q e).choose_spec.2.2

theorem map_over : map f g Q e ≫ Q.q.hom = first K (rawSum f g) ≫ K.hom := by
  apply triples_ext f g K
  · rw [← Category.assoc,map_left,Category.assoc,Over.w,← Category.assoc (sub K _),
      act_first,pullback.condition]
  · rw [← Category.assoc,map_right,Category.assoc,Over.w,← Category.assoc (sub K _),
      act_first,pullback.condition]
  · rw [← Category.assoc,map_tube,base,← Category.assoc (tube _ _ _),tube,
      Category.assoc (unfoldCyl K A).hom,act_first]
    have u : sub K (away weight A) ≫ first K A = first K (cyl A) := act_first _ _
    rw [← u,← Category.assoc (unfoldCyl _ _).hom,cyl_away,Category.assoc]

theorem map_natural (j : L ⟶ K) :
    changeBase j (rawSum f g) ≫ map f g Q e = map f g Q (j ≫ e) := by
  apply triples_ext f g L
  · have t : sub L (left f g) ≫ changeBase j (rawSum f g) =
        changeBase j X ≫ sub K (left f g) := HomotopyPushout.natural (left f g) j
    rw [← Category.assoc,t,Category.assoc,map_left,← Category.assoc,change_second,map_left]
  · have t : sub L (right f g) ≫ changeBase j (rawSum f g) =
        changeBase j Y ≫ sub K (right f g) := HomotopyPushout.natural (right f g) j
    rw [← Category.assoc,t,Category.assoc,map_right,← Category.assoc,change_second,map_right]
  · rw [← Category.assoc,Branches.tube_change,Category.assoc,map_tube,map_tube,reindex]

theorem map_chosen (K : Over B) :
    map f g Q (chosen f g Q K) = second K (rawSum f g) ≫ Q.i.left := by
  apply triples_ext f g K
  · rw [map_left,← Category.assoc (sub K _),act_second,Category.assoc]; rfl
  · rw [map_right,← Category.assoc (sub K _),act_second,Category.assoc]; rfl
  · rw [map_tube,chosen_value,← Category.assoc (tube _ _ _),tube_second,Category.assoc]; rfl

end VariableGlue
end HomotopyPushout
end RSTT.Triangulated
