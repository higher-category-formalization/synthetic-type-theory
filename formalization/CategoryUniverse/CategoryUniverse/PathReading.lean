import DirectedInverse.Path
import UniverseExtension.VerticalUnivalence

/-!
# Reading a vertical path of ordinary codes

Transpose the actual deformation into the path object of the Tarski
universe. The J-induced map then yields a function equipped with an
internal equivalence witness, with the specified endpoint families.
-/

namespace RSTT.CategoryUniverse.OrdinaryFamilies

open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Split Simplicial.Families
open Simplicial.Transfer.Reedy Simplicial.Families.Universe
open Simplicial.UniverseExtension Simplicial.DirectedUniverse Simplicial.DirectedUniverse.Inverse

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {T : Double.{u+1}} {a b : Hom T Codes.U.{u}}

/-- The transpose has the prescribed endpoint codes in the original context. -/
def transposePath (e : Deformation a b) : Hom T VerticalUA.P.H :=
  Sec.extend (terminalMap T) ⟨curry e.run, Hom.ext fun _ => Hom.ext fun _ => rfl⟩

theorem transposePath_ev (e : Deformation a b) (i : Fin 2) :
    (Vertical.ev Maps.universeDisplay i).comp (transposePath e) = e.run.comp (V.endpoint T i) :=
  congrArg (fun h => Hom.comp h (V.endpoint T i)) (uncurry_curry e.run)

theorem read_path (e : Deformation a b) :
    ∃ f : Maps.FunctionOn a b, Levelwise (Maps.total f) := by
  let z := (Maps.idToEquiv VerticalUA.Q VerticalUA.R VerticalUA.P VerticalUA.j
    VerticalUA.e).comp (transposePath e)
  let t := (Maps.witness VerticalUA.Q VerticalUA.R).comp z
  have hw := (Maps.detects_witness VerticalUA.Q VerticalUA.R VerticalUA.validQ
    VerticalUA.validR).sound t ⟨⟨z, rfl⟩⟩
  have h : Maps.endpoints.comp t = Maps.flatten.comp (VerticalUA.P.q.comp (transposePath e)) :=
    congrArg (fun h => Hom.comp h (transposePath e))
      (Maps.idToEquiv_over VerticalUA.Q VerticalUA.R VerticalUA.P VerticalUA.j VerticalUA.e)
  have h₀ : Maps.source.comp t = a :=
    (congrArg Maps.left.comp h).trans ((transposePath_ev e 0).trans e.start)
  have h₁ : Maps.target.comp t = b :=
    (congrArg Maps.right.comp h).trans ((transposePath_ev e 1).trans e.finish)
  rw [← h₀, ← h₁]
  exact ⟨Maps.read t, hw⟩

end
end RSTT.CategoryUniverse.OrdinaryFamilies
