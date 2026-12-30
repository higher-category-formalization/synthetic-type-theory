import TriangulatedModel.UaTerms

/-! # Substitution and equivalence of the represented function -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Family
section
variable {Γ Δ : Cubes.{u}} (D E : Display.{u}) (g : D.E ⟶ E.E) (a : Γ ⟶ D.V)

/-- Abstract the same operation in each context, with its induced output name. -/
def operation : Γ ⟶ (D.pi E).E :=
  ((mk D a).lam (mk E (((mk D a).coord ≫ g) ≫ E.p)) ⟨(mk D a).coord ≫ g,rfl⟩).val

theorem operation_eq (b : (mk D a).total ⟶ E.V) (v : (mk E b).Value)
    (e : v.val = (mk D a).coord ≫ g) :
    ((mk D a).lam (mk E b) v).val = operation D E g a := by
  rcases v with ⟨z,w⟩
  change z = _ at e
  subst z
  change ((mk D a).coord ≫ g) ≫ E.p = b at w
  subst b
  rfl

theorem operation_pull (f : Δ ⟶ Γ) :
    operation D E g (f ≫ a) = f ≫ operation D E g a := by
  let A := mk D a
  let C := mk E ((A.coord ≫ g) ≫ E.p)
  let v : C.Value := ⟨A.coord ≫ g,rfl⟩
  have h := congrArg Subtype.val (A.lam_pull C v f)
  refine Eq.trans ?_ h
  exact (operation_eq D E g (f ≫ a) _ (substitute v (A.lift f))
    (A.lift_coord_assoc f g)).symm

end
end Family
namespace Ua
open Universe
variable {X Y : Cubes.{u+1}} (s t : (universeType X).Value)

theorem idToEquiv_eq :
    (idToEquiv s t).val =
      Family.operation Display.universeType.identity equivDisplay canonical.left (equality s t).name :=
  Family.operation_eq _ _ _ _ _ (onPath s t) rfl

theorem pull_idToEquiv (f : Y ⟶ X) :
    (idToEquiv (change s f) (change t f)).val = f ≫ (idToEquiv s t).val := by
  have k : (equality (change s f) (change t f)).name = f ≫ (equality s t).name :=
    eq_of_heq (Family.mk.inj ((universeType X).identity_pull s t f)).2
  rw [idToEquiv_eq,idToEquiv_eq,k,Family.operation_pull]

def action : (equality s t).total ⟶ (equiv s t).total :=
  (equiv s t).pair (equality s t).projection ((equality s t).body _ (idToEquiv s t))

theorem action_coord :
    action s t ≫ (equiv s t).coord = (equality s t).coord ≫ canonical.left := by
  rw [action,Family.pair_coord,body]
  rfl

theorem action_over :
    action s t ≫ (equiv s t).projection = (equality s t).projection :=
  Family.pair_projection _ _ _

theorem action_weak : WeakEquivalence (action s t) := by
  have h : IsPullback (equiv s t).coord (equiv s t).projection
      Equivalences.display (pair s t) := (equiv s t).square
  have w : canonical.{u}.left ≫ Equivalences.display = Diagonal.endpoints U := Over.w _
  have p : Fibration (Diagonal.endpoints U.{u}) := Equivalences.path_fibration
  have q : Fibration Equivalences.display.{u} := Equivalences.display_fibration
  have h' := weak.{u}
  exact Split.weak_after_base_change (square s t) h w (action_coord s t) (action_over s t)

theorem ua_trivial : trivialFibrations _ (invertible s t).projection :=
  witnesses (pair s t)

end Ua
end RSTT.Triangulated.Context
