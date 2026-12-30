import TriangulatedModel.ToBoundary
import TriangulatedModel.RawBoundary

/-! # The three raw projections and their geometric computations -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2.Restriction
open FlatParameters RawBoundary
variable {X : Cubes.{u}} (B : Family (first X)) (z : (triangleType B).Value)

theorem side_computation :
    Conv (.one .fst restrict) (TT.side t 2) ∧
    opened B z ≫ (pathType B).projection ≫ (sectionType B).again.projection =
      (sectionType B).graph (sideSection B z) ∧
    (I X).body B (sideSection B z) = sideBody B z ∧
    side X ≫ tripleRank X = topVar X ≫ Simplicial.post face01 :=
  ⟨projections.1,side_eq B z,Family.beta _ _ _,side_rank X⟩

theorem diag_computation :
    Conv (.one .fst (.one .snd restrict)) (TT.diag t 2) ∧
    opened B z ≫ (pathType B).projection ≫ (sectionType B).lift (sectionType B).projection =
      (sectionType B).graph (diagSection B z) ∧
    (I X).body B (diagSection B z) = diagBody B z ∧
    diag X ≫ tripleRank X = topVar X ≫ Simplicial.post face02 :=
  ⟨projections.2.1,diag_eq B z,Family.beta _ _ _,diag_rank X⟩

theorem common_computation (Γ : Env) :
    Judges (context Γ) restrict (TT.boundary A 2) ∧
    Conv (.one .snd (.one .snd restrict)) (TT.common t 2) ∧
    opened B z ≫ (pathType B).coord = (path B z).val ∧
    (path B z).val ≫ Contracts.src B.d.p = (start B (sideSection B z)).val ∧
    (path B z).val ≫ Contracts.tgt B.d.p = (start B (diagSection B z)).val ∧
    (path B z).val = (start B (sideSection B z)).val ≫ Identity.refl B.d.p :=
  ⟨typed Γ,projections.2.2,common_eq B z,start_value B z,end_value B z,path_refl B z⟩

end A2.Restriction
end RSTT.Triangulated.Context
