import ReedyModel.Restriction
import LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

/-! Use the ordinary HCFP types at the public boundary. The chosen
presentation is componentwise the identity on the underlying sets. -/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Split.External.Native
open Transfer Transfer.Double Transfer.Reedy
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

theorem presented (X : BisimplicialSet.{u}) : obj (dataOf X) = X := by
  refine CategoryTheory.Functor.ext_of_iso (present X) (fun m => ?_) ?_
  · exact CategoryTheory.Functor.ext_of_iso ((present X).app m) (fun _ => rfl)
      (fun _ => by ext x; rfl)
  · intro m
    ext n x
    rw [eqToHom_app]
    rfl

variable {E X : Double.{u}}

def read (p : obj E ⟶ obj X) : Hom E X :=
  raw ((Functor.currying.counitIso.app (diagram E)).inv ≫
    Functor.uncurry.map p ≫ (Functor.currying.counitIso.app (diagram X)).hom)

theorem read_map (p : obj E ⟶ obj X) : map (read p) = p := by
  ext m n x
  rfl

def vertex (a : Hom terminal X) :=
  vertexMapEquiv (obj X) (Restriction.terminalObject.from vertexObject ≫ map a)

def toPoint (a : Vertex (obj X)) : Hom terminal X :=
  read (vertexObjectIsTerminal.from (obj terminal) ≫ (vertexMapEquiv (obj X)).symm a)

theorem at_vertex (a : Vertex (obj X)) : vertex (toPoint a) = a := by
  unfold vertex toPoint
  rw [read_map, ← Category.assoc, vertexObjectIsTerminal.hom_ext
    (Restriction.terminalObject.from vertexObject ≫ vertexObjectIsTerminal.from (obj terminal))
    (𝟙 vertexObject),Category.id_comp,Equiv.apply_symm_apply]

end
end RSTT.Simplicial.Split.External.Native
