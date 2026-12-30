import MRsk
import MRskTransfer.Geometry

/-!
# From an accepted excerpt to a fixed-source HCFP arrow

Only the certificate supplies a derivation and the comparison term.
The public pinned specialization takes an ordinary Reedy fibrancy
hypothesis and a vertex. Its left side uses the interpreted section.
-/
namespace MRsk
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Split
open Transfer Transfer.Double Transfer.Reedy Families Parameter Pasting
open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

noncomputable section
universe u

namespace Verified

variable {b : Bytes} {a : Artifact} (v : Verified b a)

/-- Change the type by the proved substitution formula, retaining the
term from the checked source on the left. -/
def typing : HasType B Γ a.program.idTerm (Segal.hom A x x) :=
  v.checked.type_eq ▸ v.checked.typed

variable {W Y : Double.{u}} (h : IsReedyFibrant (obj Y)) (y : Hom W Y)

def line : Pasting.Path W Y := Geometry.readLine h y v.typing

theorem endpoints : src (v.line h y) = y ∧ tgt (v.line h y) = y :=
  Geometry.readLine_endpoints h y v.typing

theorem line_eq : v.line h y = y.comp (fst W Line) :=
  Geometry.readLine_eq h y v.typing v.checked.asIdentity

open ArrowColumns in
theorem vertex_eq (z : Hom terminal Y) :
    toFiber z 0 0 (Geometry.based h z v.typing) =
      vertexMapEquiv _ (constantArrowPoint (obj Y) (vertex z)) :=
  Geometry.readVertex_eq h z v.typing v.checked.asIdentity

variable {Z : BisimplicialSet.{u}} (hz : IsReedyFibrant Z) (z : Vertex Z)

def arrow : vertexObject ⟶ arrows Z z :=
  Geometry.readHCFP hz z v.typing

theorem arrow_eq : v.arrow hz z = constantArrowPoint Z z :=
  Geometry.readHCFP_eq hz z v.typing v.checked.asIdentity

end Verified

namespace Pinned

variable {Z : BisimplicialSet.{u}} (h : IsReedyFibrant Z) (z : Vertex Z)

def idHom : vertexObject ⟶ arrows Z z := verified.arrow h z

theorem idHom_eq : idHom h z = constantArrowPoint Z z :=
  verified.arrow_eq h z

end Pinned
end
end MRsk
