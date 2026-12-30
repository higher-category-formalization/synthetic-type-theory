import CoherentYoneda
import RezkExamples.Core

/-! From the interpretation of the RSTT Rezk predicate to the
covariant Yoneda functor of the chosen HCFP object. -/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open RSTT.ClassifyingDiagram
open RSTT.Simplicial.Split.RezkExamples

namespace RSTT.YonedaBridge.Examples
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500

variable {X : BisimplicialSet.{u}}

/-- Ordinary Lean application with the semantic hypothesis exposed. -/
theorem ofRealization (r : IsReedyFibrant X) (h : RealizesRezk (reedy r)) :
    SimplicialMap.IsFullyFaithful (covariant X) :=
  covariantFullyFaithful ((comparison r).mp h)

theorem allParameters (r : IsReedyFibrant X) (h : RealizesRezk (reedy r)) (a : Vertex X) :
    ∃ f : Pair.overBase a ⟶ Simplicial.SpaceBridge.spec (Fixed.valueAt (Pair.opVertex a)),
      ∀ {K : SSet.{u+1}} (k : K ⟶ U.obj (Pair.Q X).op.op),
        simplicialGeometricWeakEquivalences ((Over.pullback k).map f).left :=
  Pair.allTests a ((comparison r).mp h)

open Pair RSTT.Simplicial.Split.Representable in
/-- A comparison obtained from a genuine family of maps, uniquely
determined in the Kan homotopy category. It computes the action of
the decoded functor without requiring a choice of lift from the caller. -/
theorem action (r : IsReedyFibrant X) (h : RealizesRezk (reedy r)) (a b : Vertex X) :
    let c := (comparison r).mp h
    letI : (Q X).op.Quasicategory := opCategory c
    ∃! i : k.obj (maps a b) ≅ k.obj (sections a b),
      (∃ (F : Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom),
        i = viaFamily a b c F e) ∧
      (transferred a b c).inv ≫ i.hom ≫ k.map (rowEval a b) ≫
        toKanHomotopyCategory.map (align (Q := Q X) (source a) (source b)).hom ≫
        (Printed.value (opVertex a) (opVertex b)).hom ≫
        (Printed.classify (opVertex a) (opVertex b)).inv ≫ (commonOutput a b).inv =
      (input a b c).hom ≫ toKanHomotopyCategory.map (newMap a b) := by
  let c := (comparison r).mp h
  let : (Q X).op.Quasicategory := opCategory c
  obtain ⟨F,e⟩ := existsComparison a b c
  refine ⟨viaFamily a b c F e, ⟨⟨F,e,rfl⟩, compatible a b c F e⟩, ?_⟩
  rintro i ⟨⟨G,d,rfl⟩,_⟩
  apply Iso.ext
  apply (cancel_mono (invert _ (opLift_weak (row_weak a b c))).hom).mp
  exact (viaFamily_square a b c G d).trans (viaFamily_square a b c F e).symm

theorem finiteSkeleton :
    SimplicialMap.IsFullyFaithful (covariant (diagram Pointed.Size)) :=
  ofRealization (complete Pointed.Size).1.1 skeleton

theorem finitePointed :
    SimplicialMap.IsFullyFaithful (covariant (diagram Pointed.All)) :=
  ofRealization (complete Pointed.All).1.1 allPointed

theorem finiteRepresentable (a : Vertex (diagram Pointed.All)) :
    Simplicial.SpaceBridge.Rel (Pair.overBase a)
      (Simplicial.SpaceBridge.spec (Fixed.valueAt (Pair.opVertex a))) :=
  allParameters (complete Pointed.All).1.1 allPointed a

end
end RSTT.YonedaBridge.Examples
