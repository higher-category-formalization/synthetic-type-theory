import TriangulatedModel.TriangleCommon
import TriangulatedModel.BoundaryPairs
import TriangulatedSyntax.Local

/-!
# Restriction to the first side and the diagonal with their common path

The codomain is a double dependent sum. Unpacking the resulting term
recovers both sections and the path induced by the original triangle.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2.Restriction
variable {X : Cubes.{u}} (A : Family (first X))

def evaluate : ((atZero A).pull (sectionType A).projection).Value :=
  ⟨(I X).evaluateAt A (value (lo X)),(I X).evaluateAt_over A _⟩

theorem evaluate_start (f : (sectionType A).Value) :
    (sectionType A).atArg (atZero A) (evaluate A) f = start A f :=
  Subtype.ext ((I X).evaluateAt_graph A (value (lo X)) f)

abbrev boundary := Boundary.pairs (sectionType A) (atZero A) (evaluate A)
abbrev pathType := Boundary.condition (sectionType A) (atZero A) (evaluate A)
abbrev unpack := (Boundary.encode (sectionType A) (atZero A) (evaluate A)).inv

variable (t : (triangleType A).Value)

def witness :=
  align (atZero A) (evaluate_start A (sideSection A t)).symm
    (evaluate_start A (diagSection A t)).symm (path A t)

def toBoundary : (boundary A).Value :=
  Boundary.pack _ _ _ (sideSection A t) (diagSection A t) (witness A t)

def opened : X ⟶ (pathType A).total :=
  (boundary A).graph (toBoundary A t) ≫ unpack A

theorem opened_eq : opened A t =
    Boundary.triple _ _ _ (sideSection A t) (diagSection A t) (witness A t) :=
  Boundary.unpack _ _ _ _ _ _

theorem side_eq : opened A t ≫ (pathType A).projection ≫ (sectionType A).again.projection =
    (sectionType A).graph (sideSection A t) := by
  rw [opened_eq,← Category.assoc,Boundary.triple_proj,Boundary.coords_first]

theorem diag_eq :
    opened A t ≫ (pathType A).projection ≫ (sectionType A).lift (sectionType A).projection =
      (sectionType A).graph (diagSection A t) := by
  rw [opened_eq,← Category.assoc,Boundary.triple_proj,Boundary.coords_second]

theorem common_eq : opened A t ≫ (pathType A).coord = (path A t).val := by
  rw [opened_eq,Boundary.triple_path]
  rfl

theorem common_refl :
    opened A t ≫ (pathType A).coord = (start A (sideSection A t)).val ≫ Identity.refl A.d.p := by
  rw [common_eq,path_refl]

end A2.Restriction
end RSTT.Triangulated.Context
