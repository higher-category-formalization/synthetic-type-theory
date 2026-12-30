import Straightening.BaseChange
import Straightening.LiftedPaths

/-!
# Restriction with a simplicial parameter for the map of bases

The two-variable map acts on an arbitrary simplex of the internal
Hom of bases together with a simplex of the same dimension of the
cocartesian category. Its composition law is a homotopy on the
entire product with both Hom objects.
-/

open CategoryTheory MonoidalClosed MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] funCat_quasicategory cocart_quasicategory

abbrev BaseMaps (T S : SSet.{u}) := functorSimplicialSet (lift.obj T) (lift.obj S)

/-- Composition in the ordinary diagram category. -/
def preAction (S T : SSet.{u}) : BaseMaps T S ⊗ FunCat S ⟶ FunCat T :=
  MonoidalClosed.comp _ _ _

/-- Transport composition across the equivalence. -/
def baseAction (S T : SSet.{u}) : BaseMaps T S ⊗ Cocart S ⟶ Cocart T :=
  BaseMaps T S ◁ straightenFunctor S ≫ preAction S T ≫ unstraightenFunctor T

variable (S T R : SSet.{u})

theorem baseAction_straighten :
    AreHomotopic (baseAction S T ≫ straightenFunctor T)
      (BaseMaps T S ◁ straightenFunctor S ≫ preAction S T) := by
  simpa only [baseAction, Category.assoc, Category.comp_id] using
    (straightening_equivalence T).1.comp_left
      (BaseMaps T S ◁ straightenFunctor S ≫ preAction S T)

theorem baseAction_unstraighten :
    AreHomotopic (BaseMaps T S ◁ unstraightenFunctor S ≫ baseAction S T)
      (preAction S T ≫ unstraightenFunctor T) := by
  have h := tensor_post (straightening_equivalence S).1
    (preAction S T ≫ unstraightenFunctor T)
  rw [whiskerLeft_comp_assoc, whiskerLeft_id, Category.id_comp] at h
  exact h

private theorem at_vertex {A B C D E : SSet.{u}} (f : A ⟶ B)
    (l : C ⟶ (ihom B).obj D) (r : (ihom A).obj D ⟶ E) :
    (λ_ C).inv ≫ curry' f ▷ C ≫ (ihom A).obj B ◁ l ≫ MonoidalClosed.comp A B D ≫ r =
      l ≫ (pre f).app D ≫ r := by
  rw [← whisker_exchange_assoc, curry'_whiskerRight_comp_assoc,
    ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

theorem baseAction_at (t : T ⟶ S) :
    (λ_ (Cocart S)).inv ≫ curry' (lift.map t) ▷ Cocart S ≫ baseAction S T = reindex t :=
  at_vertex (lift.map t) (straightenFunctor S) (unstraightenFunctor T)

theorem baseAction_id :
    AreHomotopic ((λ_ (Cocart S)).inv ≫ curry' (lift.map (𝟙 S)) ▷ Cocart S ≫ baseAction S S)
      (𝟙 (Cocart S)) := by
  rw [baseAction_at]
  exact reindex_id S

private theorem assoc_action {A B C D E F : SSet.{u}}
    (l : E ⟶ (ihom C).obj D) (r : (ihom A).obj D ⟶ F) :
    (ihom A).obj B ◁ (ihom B).obj C ◁ l ≫
      (ihom A).obj B ◁ MonoidalClosed.comp B C D ≫ MonoidalClosed.comp A B D ≫ r =
    (α_ _ _ _).inv ≫ MonoidalClosed.comp A B C ▷ E ≫
      (ihom A).obj C ◁ l ≫ MonoidalClosed.comp A C D ≫ r := by
  rw [← MonoidalClosed.assoc_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]

theorem baseAction_comp :
    AreHomotopic
      (BaseMaps R T ◁ baseAction S T ≫ baseAction T R)
      ((α_ (BaseMaps R T) (BaseMaps T S) (Cocart S)).inv ≫
        MonoidalClosed.comp (lift.obj R) (lift.obj T) (lift.obj S) ▷ Cocart S ≫
          baseAction S R) := by
  have h := tensor_post (baseAction_straighten S T) (preAction T R ≫ unstraightenFunctor R)
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc] at h
  unfold preAction BaseMaps functorSimplicialSet at h
  rw [assoc_action (B := lift.obj T) (straightenFunctor S) (unstraightenFunctor R)] at h
  exact h

theorem reindex_homotopic [S.Quasicategory] {t r : T ⟶ S} (h : AreHomotopic t r) :
    AreHomotopic (reindex t) (reindex r) := by
  rw [← baseAction_at, ← baseAction_at]
  exact (specialize_lifted h (baseAction S T)).comp_left _

end RSTT.Grothendieck.Straightening
