import TwistedHCFP.Laws

/-!
# Yoneda evaluation in the coefficient variable

Evaluate HCFP's map into sections at a probe of the source family.
For a triangle of parameterized transformations, acting on the result by
the second edge agrees up to homotopy with evaluating the long edge.
The Yoneda probe is the image of the literal identity of the strict slice.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.GrothCoefficient
open TwistedTransfer

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

section Probe

variable {B C D E T : SSet.{u}} (p : E ⟶ C) (J F : B ⟶ C)
    (hp : leftFibrations p)

/-- The section of the source family specified by a probe, constant in T. -/
def initialSection (i : D ⟶ pullback p J) (T : SSet.{u}) :
    T ⟶ sectionSpace p ((i ≫ pullback.snd p J) ≫ J) :=
  (sectionSpaceHomEquiv p _ T).symm
    ⟨fst D T ≫ i ≫ pullback.fst p J, by simp only [Category.assoc, pullback.condition]⟩

/-- Restrict the actual Grothendieck action to the probe. -/
def evaluate (i : D ⟶ pullback p J) :
    diagramRightMappingSpace J F ⟶ sectionSpace p ((i ≫ pullback.snd p J) ≫ F) :=
  diagramRightMappingToSections p J F hp ≫
    sectionSpaceRestriction i p (diagramSourceProjection p J ≫ F)

/-- Both descriptions use exactly the same chosen lift. -/
theorem evaluate_apply (i : D ⟶ pullback p J) (q : T ⟶ diagramRightMappingSpace J F) :
    q ≫ evaluate p J F hp i =
      Laws.applyTo p J F hp q (i ≫ pullback.snd p J) (initialSection p J i T) := by
  apply (sectionSpaceHomEquiv p _ T).injective
  apply Subtype.ext
  rw [evaluate, ← Category.assoc q]
  refine (sectionSpaceHomEquiv_comp_restriction p _ i
    (q ≫ diagramRightMappingToSections p J F hp)).trans ?_
  simp only [Laws.applyTo, Equiv.apply_symm_apply, initialSection]
  refine congrArg (fun k : D ⊗ T ⟶ pullback p J ⊗ T => k ≫ Laws.endpoint p J F hp q) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply pullback.hom_ext <;> simp
  · simp

/-- Naturality for an arbitrary source probe, including simplicial parameters
in both transformations and in the witness for their composition. -/
theorem naturality (G : B ⟶ C) (i : D ⟶ pullback p J)
    (q : T ⟶ diagramRightMappingSpace J F)
    (r : T ⟶ diagramRightMappingSpace F G)
    (s : T ⟶ diagramRightMappingSpace J G)
    (w : T ⊗ Δ[2] ⟶ (ihom B).obj C)
    (a : T ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ w = Laws.cylinder q)
    (b : T ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ w = Laws.cylinder r)
    (c : T ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ w = Laws.cylinder s) :
    Nonempty (SSet.Homotopy
      (Laws.applyTo p F G hp r (i ≫ pullback.snd p J) (q ≫ evaluate p J F hp i))
      (s ≫ evaluate p J G hp i)) := by
  rw [evaluate_apply, evaluate_apply]
  exact Laws.diagram_triangle p J F hp G (i ≫ pullback.snd p J) q r s w a b c
    (initialSection p J i T)

end Probe

section Yoneda

variable {A : SSet.{u}} (x : A _⦋0⦌)

/-- The point of the representable family at which evaluation takes place. -/
abbrev identityProbe :=
  printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x

/-- Its projection is the original vertex in the lifted opposite. -/
theorem identityProbe_projection :
    identityProbe x ≫ pullback.snd pointedSpacesProjection (printedYonedaPresheaf x) =
      SSet.const (printedYonedaEvaluationVertex x) := by
  rw [identityProbe, Category.assoc, printedYonedaStrictToPullback_projection,
    printedYonedaStrictIdentity_projection]

variable (F G : SSet.uliftFunctor.{u + 1, u}.obj A.op ⟶ spaces.{u})

/-- Evaluation at the identity with an arbitrary presheaf of spaces as target. -/
abbrev yonedaEvaluation :=
  evaluate pointedSpacesProjection (printedYonedaPresheaf x) F
    leftFibrations_pointedSpacesProjection (identityProbe x)

/-- The coefficient arrow r acts on the value of q at the identity.
The comparison with s takes place in the section space over the same point. -/
theorem yoneda_naturality {T : SSet.{u + 1}}
    (q : T ⟶ diagramRightMappingSpace (printedYonedaPresheaf x) F)
    (r : T ⟶ diagramRightMappingSpace F G)
    (s : T ⟶ diagramRightMappingSpace (printedYonedaPresheaf x) G)
    (w : T ⊗ Δ[2] ⟶ (ihom (SSet.uliftFunctor.{u + 1, u}.obj A.op)).obj spaces.{u})
    (a : T ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ w = Laws.cylinder q)
    (b : T ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ w = Laws.cylinder r)
    (c : T ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ w = Laws.cylinder s) :
    Nonempty (SSet.Homotopy
      (Laws.applyTo pointedSpacesProjection F G leftFibrations_pointedSpacesProjection r
        (identityProbe x ≫ pullback.snd pointedSpacesProjection (printedYonedaPresheaf x))
        (q ≫ yonedaEvaluation x F))
      (s ≫ yonedaEvaluation x G)) :=
  naturality pointedSpacesProjection (printedYonedaPresheaf x) F
    leftFibrations_pointedSpacesProjection G (identityProbe x) q r s w a b c

end Yoneda
end
end RSTT.GrothCoefficient
