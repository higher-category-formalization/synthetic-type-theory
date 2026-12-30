import TwistedHCFP.Laws
import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison

/-!
# The action on a strict representable

The comparison from the strict slice to a classifier pullback gives a
canonical input to the action of a transformation. Evaluating the action
on that input is strictly the restriction of the endpoint section.
For a representable target this computes HCFP's printed section map.
Composition is witnessed by a triangle, with the parameter retained.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.GrothRepresentable
open TwistedTransfer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

section Restriction
open CartesianMonoidalCategory

variable {B C D E T : SSet.{u}} (p : E ⟶ C) (F G : B ⟶ C)
  (j : D ⟶ pullback p F) (d : D ⟶ B) (e : j ≫ pullback.snd p F = d)

/-- The section over `d` exhibited by a map `j` over the base.
The parameter in this section is constant. -/
def tautological (e : j ≫ pullback.snd p F = d) (T : SSet.{u}) :
    T ⟶ sectionSpace p (d ≫ F) :=
  (sectionSpaceHomEquiv p (d ≫ F) T).symm
    ⟨fst D T ≫ j ≫ pullback.fst p F, by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc j, e]⟩

private theorem cast_run {f g : D ⟶ C} (h : f = g) (a : T ⟶ sectionSpace p f) :
    (sectionSpaceHomEquiv p g T (a ≫ eqToHom (congrArg (sectionSpace p) h))).val =
      (sectionSpaceHomEquiv p f T a).val := by
  subst g
  simp

/-- The action on the tautological input uses exactly the original
prism lift. No comparison of two different choices of lift is needed. -/
theorem apply_tautological (hp : leftFibrations p)
    (q : T ⟶ diagramRightMappingSpace F G) :
    Laws.applyTo p F G hp q d (tautological p F j d e T) =
      q ≫ diagramRightMappingToSections p F G hp ≫
        sectionSpaceRestriction j p (diagramSourceProjection p F ≫ G) ≫
        eqToHom (congrArg (sectionSpace p)
          (show j ≫ diagramSourceProjection p F ≫ G = d ≫ G by
            rw [diagramSourceProjection, ← Category.assoc, e])) := by
  apply (sectionSpaceHomEquiv p _ _).injective
  apply Subtype.ext
  rw [← Category.assoc q, ← Category.assoc (q ≫ diagramRightMappingToSections p F G hp),
    cast_run p (show j ≫ diagramSourceProjection p F ≫ G = d ≫ G by
      rw [diagramSourceProjection, ← Category.assoc, e]),
    sectionSpaceHomEquiv_comp_restriction]
  simp only [Laws.applyTo, Equiv.apply_symm_apply, tautological]
  suffices h : CartesianMonoidalCategory.lift
      (pullback.lift (fst D T ≫ j ≫ pullback.fst p F) (fst D T ≫ d)
        (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc j,
          e, Category.assoc]))
      (snd D T) = j ▷ T by
    exact congrArg (fun k => k ≫ Laws.endpoint p F G hp q) h
  apply CartesianMonoidalCategory.hom_ext
  · apply pullback.hom_ext <;> simp [e]
  · simp

end Restriction

variable {A : SSet.{u}} {T : SSet.{u+1}} (x y z : A _⦋0⦌)

local notation "p" => pointedSpacesProjection
local notation "hp" => leftFibrations_pointedSpacesProjection
local notation "J(" a ")" => printedYonedaPresheaf a
local notation "d(" a ")" => printedYonedaStrictProjection a
local notation "M(" a ", " b ")" =>
  HigherToposTheory.rightMappingSpace (printedYonedaVertex a) (printedYonedaVertex b)

/-- The same change of endpoints used by the printed section map. -/
def diagramCast : M(x, y) ⟶ diagramRightMappingSpace J(x) J(y) :=
  eqToHom (by rw [printedYonedaPresheaf_asVertex x, printedYonedaPresheaf_asVertex y])

/-- The family of arrows into x on the literal strict slice. -/
abbrev generic (T : SSet.{u+1}) : T ⟶ sectionSpace p (d(x) ≫ J(x)) :=
  tautological p J(x) (printedYonedaStrictToPullback x) d(x)
    (printedYonedaStrictToPullback_projection x) T

/-- The comparison holds before taking homotopy classes and for all
simplicial parameters, including the full right mapping space. -/
theorem printed_apply (q : T ⟶ M(x, y)) :
    Laws.applyTo p J(x) J(y) hp (q ≫ diagramCast x y) d(x) (generic x T) =
      q ≫ printedYonedaRightMappingToSections x y := by
  rw [generic, apply_tautological, printedYonedaRightMappingToSections,
    diagramCast, Category.assoc q]

variable (F : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u})

/-- Postcompose a printed transformation with a transformation into
an arbitrary presheaf. The triangle lives in the presheaf category. -/
theorem postcompose (q : T ⟶ M(x, y)) (r : T ⟶ diagramRightMappingSpace J(y) F)
    (s : T ⟶ diagramRightMappingSpace J(x) F)
    (w : T ⊗ Δ[2] ⟶ (ihom ((SSet.uliftFunctor.{u+1,u}).obj A.op)).obj spaces.{u})
    (a : T ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ w = Laws.cylinder (q ≫ diagramCast x y))
    (b : T ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ w = Laws.cylinder r)
    (c : T ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ w = Laws.cylinder s) :
    Nonempty (SSet.Homotopy
      (Laws.applyTo p J(y) F hp r d(x) (q ≫ printedYonedaRightMappingToSections x y))
      (Laws.applyTo p J(x) F hp s d(x) (generic x T))) := by
  rw [← printed_apply]
  exact Laws.diagram_triangle p J(x) J(y) hp F d(x)
    (q ≫ diagramCast x y) r s w a b c (generic x T)

section Triangle
variable (q : T ⟶ M(x, y)) (r : T ⟶ M(y, z)) (s : T ⟶ M(x, z))
    (w : T ⊗ Δ[2] ⟶ (ihom ((SSet.uliftFunctor.{u+1,u}).obj A.op)).obj spaces.{u})
    (a : T ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ w = Laws.cylinder (q ≫ diagramCast x y))
    (b : T ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ w = Laws.cylinder (r ≫ diagramCast y z))
    (c : T ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ w = Laws.cylinder (s ≫ diagramCast x z))
include a b c

/-- The section obtained by postcomposing over the original strict slice
is homotopic to the section of the long edge of the same triangle. -/
theorem printed_triangle :
    Nonempty (SSet.Homotopy
      (Laws.applyTo p J(y) J(z) hp (r ≫ diagramCast y z) d(x)
        (q ≫ printedYonedaRightMappingToSections x y))
      (s ≫ printedYonedaRightMappingToSections x z)) := by
  rw [← printed_apply x z s]
  exact postcompose x y J(z) q (r ≫ diagramCast y z) (s ≫ diagramCast x z) w a b c

/-- Evaluating that homotopy at the original identity gives a homotopy
in the actual pointed fiber of the third representable at x. -/
theorem identity_triangle :
    Nonempty (SSet.Homotopy
      (Laws.applyTo p J(y) J(z) hp (r ≫ diagramCast y z) d(x)
        (q ≫ printedYonedaRightMappingToSections x y) ≫
          printedYonedaSectionIdentityEvaluation x z)
      (s ≫ printedYonedaRightMappingToSections x z ≫
        printedYonedaSectionIdentityEvaluation x z)) := by
  obtain ⟨h⟩ := printed_triangle x y z q r s w a b c
  rw [← Category.assoc s]
  exact ⟨SSet.RelativeMorphism.Homotopy.postcomp h
    (SSet.RelativeMorphism.botEquiv.symm (printedYonedaSectionIdentityEvaluation x z))
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩

end Triangle
end
end RSTT.GrothRepresentable
