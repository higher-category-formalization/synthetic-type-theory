import TriangulatedModel.SpecSum
import TriangulatedModel.ModalPi

/-!
# The closed Axiom 8 term

The product over a flat universe variable is the modal function
type of the split model. Its body is the displayed dependent sum of
the representing type, counit, and the product of equivalence tests.
The computation at a flat argument exposes the chosen tuple.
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

namespace Crisp.Spec.Package
open Generic Context

variable (n : ℕ)

def result (n : ℕ) : Display.{u+1} := ⟨_,_,(model.{u} n).q.hom,(model n).fib⟩

variable {Γ Δ : Cubes.{u+1}} (x : Γ ⟶ constant.obj names.{u})

abbrev atParam : Family Γ := ⟨result n,x⟩

def term : (atParam n x).Value :=
  ⟨x ≫ sectionMap n,by
    change (_ ≫ _) ≫ (model n).q.hom = x
    rw [Category.assoc,section_over,Category.comp_id]⟩

theorem term_pull (f : Δ ⟶ Γ) :
    term n (f ≫ x) = substitute (term n x) f := Subtype.ext (Category.assoc _ _ _)

abbrev inputs (Γ : Cubes.{u+1}) : Family (shapeLock.obj Γ) := universeType _

abbrev body (n : ℕ) (Γ : Cubes.{u+1}) : Family (Locked.total .flat (inputs Γ)) :=
  atParam n (Locked.coord .flat (inputs Γ))

abbrev specification (n : ℕ) (Γ : Cubes.{u+1}) : Family Γ :=
  Locked.pi .flat (inputs Γ) (body n Γ)

def axiom8 (n : ℕ) (Γ : Cubes.{u+1}) : (specification n Γ).Value :=
  Locked.lam .flat (inputs Γ) (body n Γ) (term n (Locked.coord .flat (inputs Γ)))

variable (a : (inputs Γ).Value)

abbrev applied := Locked.app .flat (inputs Γ) (body n Γ) (axiom8 n Γ) a

theorem beta :
    (applied n a).val = shapeDiscrete.homEquiv Γ Universe.U a.val ≫ sectionMap n := by
  have w := congrArg Subtype.val (Locked.app_beta .flat (inputs Γ) (body n Γ)
    (term n (Locked.coord .flat (inputs Γ))) a)
  refine w.trans ?_
  change Locked.graph .flat (inputs Γ) a ≫ Locked.coord .flat (inputs Γ) ≫ sectionMap n = _
  rw [← Category.assoc,Locked.graph_coord]
  rfl

theorem applied_pull (f : Δ ⟶ Γ) :
    (applied n (Context.change a (shapeLock.map f))).val = f ≫ (applied n a).val := by
  rw [beta,beta]
  change shapeDiscrete.homEquiv Δ Universe.U (shapeLock.map f ≫ a.val) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left,Category.assoc]

def closed : (specification n (⊤_ Cubes.{u+1})).Value := axiom8 n _

end Crisp.Spec.Package
end RSTT.Triangulated
