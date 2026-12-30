import Straightening.Bridge
import HigherToposTheory.Chapter3.MarkedPushoutObjectwiseFibrancy
import HigherToposTheory.Chapter3.MarkedModelTransport

/-!
# A representative attached to the input functor

Take the actual coherent realization of the classifier and restrict
the ambient marked evaluation diagram along it. Its unstraightening
is isomorphic to the naturally marked Grothendieck construction.
A projective cofibrant replacement now computes the derived Hom.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening.Canonical

open Construction Diagram Enriched
open HomotopicalAlgebra MarkedSSet

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] sliceModel diagramModel

variable {B : SSet.{u+1}} (F G : B ⟶ catInfinity.{u})

def transpose : Label B.op ⟶ ambientOppositeQuasicategories.{u} :=
  (coherentRealizationAdjunction.homEquiv _ _).symm (code F)

def evaluation : Diagrams B.op :=
  (MarkedSimplicialPresheafDiagram.restrict (transpose F)).obj ambientMarkedEvaluation.{u}

/-- Before replacement, the comparison is an isomorphism in the marked slice. -/
def evaluationIso : marked (code F) ≅ (unstraightening B.op).obj (evaluation F) := by
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}
  have h : coherentRealization.map (code F) ≫ ψ = 𝟙 _ ≫ transpose F := by
    rw [Category.id_comp]
    exact (coherentRealizationAdjunction.homEquiv_counit _ _ (code F)).symm
  exact markedIso (code F) ≪≫
    (coherentMarkedUnstraighteningPullbackIso (code F) (transpose F) (𝟙 _) ψ h).app
      ambientMarkedEvaluation.{u}

theorem evaluation_fibrant : IsFibrant (evaluation F) := by
  obtain ⟨M, _, _, hF, hA, _⟩ := exists_absoluteMarkedModelCategory.{u+1}
  let : ModelCategory MarkedSSet.{u+1} := M
  rw [inf_comm] at hF
  apply (MarkedSimplicialPresheafDiagram.isFibrant_projective_iff_values
    (models B.op).diagFib hF _).mpr
  intro b
  let D := (show SmallQuasicategory.{u}ᵒᵖ from (transpose F).obj b).unop
  let C := (SSet.uliftFunctor.{u+1,u}).obj D.1
  let : C.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D.1).mpr D.2
  refine (hA _).mpr ⟨inferInstanceAs C.Quasicategory, ?_⟩
  intro e
  change (Δ[1] ⟶ C) at e
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ha : SSet.yonedaEquiv.symm a.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  change IsCartesianEdge (stdSimplex.isTerminalObj₀.from C) e ↔ Nonempty a.InvStruct
  conv_lhs => rw [← ha]
  exact (isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ a).trans
    (isIso_homMk_iff_nonempty_invStruct a)

/-- The chosen diagram uses F alone, independently of any comparison
to a different fibration classified by F. -/
def representative : BifibrantObject (Diagrams B.op) := by
  have hF := evaluation_fibrant F
  let Q := CofibrantObject.HoCat.resolutionObj (evaluation F)
  exact ⟨Q, inferInstanceAs (IsCofibrant Q), inferInstanceAs (IsFibrant Q)⟩

def replacement : (representative F).obj ⟶ evaluation F :=
  CofibrantObject.HoCat.pResolutionObj (evaluation F)

theorem replacement_weak :
    MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences (Label B.op)
      (replacement F) := by
  rw [← (models B.op).diagWeak, ← weakEquivalence_iff]
  exact inferInstanceAs (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj (evaluation F)))

def project : Image (representative F) ⟶ marked (code F) :=
  (enrichedUnderlying (unstraightening B.op)).map (replacement F) ≫ (evaluationIso F).inv

theorem project_weak : IsCartesianEquivalence (project F) := by
  have hF := evaluation_fibrant F
  have hw : WeakEquivalence (replacement F) :=
    inferInstanceAs (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj (evaluation F)))
  have h := (weakEquivalence_iff _).mp
    ((adjunction B.op).map_fibrant_weakEquivalence (replacement F))
  rw [(models B.op).sliceWeak] at h
  exact (cartesianEquivalences _).comp_mem _ _ h (isCartesianEquivalence_of_isIso _)

/-- Lift along the original projective trivial fibration. This gives
a strict section of the comparison in the marked slice. -/
theorem exists_section : ∃ s : marked (code F) ⟶ Image (representative F),
    s ≫ project F = 𝟙 _ := by
  let A := marked (code F)
  let R := enrichedUnderlying (unstraightening B.op)
  let p := R.map (replacement F)
  have hC : IsCofibrant A := isCofibrant_markedSSetOver _ (models B.op).sliceCof A
  have ht : trivialFibrations (Diagrams B.op) (replacement F) :=
    (mem_trivialFibrations_iff _).mpr ⟨
      inferInstanceAs (Fibration (CofibrantObject.HoCat.pResolutionObj (evaluation F))),
      inferInstanceAs (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj (evaluation F)))⟩
  rw [← cofibrations_rlp] at ht
  have h : HasLiftingProperty (initial.to A) p :=
    ((coherentMarkedStraighteningEnrichedAdjunction (𝟙 (Label B.op))).hasLiftingProperty_iff
      (initial.to A) (replacement F)).mp
      (ht _ ((adjunction B.op).map_cofibration _ (mem_cofibrations (initial.to A))))
  have sq : CommSq (initial.to _) (initial.to A) p (evaluationIso F).hom :=
    ⟨initial.hom_ext _ _⟩
  refine ⟨sq.lift, ?_⟩
  change sq.lift ≫ p ≫ (evaluationIso F).inv = 𝟙 _
  rw [← Category.assoc, sq.fac_right, Iso.hom_inv_id]

def resolution : Resolution (marked (code F)) := by
  let s := (exists_section F).choose
  have right : (loc B.op).map s ≫ (loc B.op).map (project F) = 𝟙 _ := by
    rw [← Functor.map_comp, show s ≫ project F = 𝟙 _ from (exists_section F).choose_spec,
      CategoryTheory.Functor.map_id]
  have h : WeakEquivalence (project F) := by
    rw [weakEquivalence_iff, (models B.op).sliceWeak]
    exact project_weak F
  letI : IsIso ((loc B.op).map (project F)) :=
    (weakEquivalence_iff_localization_isIso _).mp h
  exact ⟨representative F, project F, s, by
    rw [← cancel_mono ((loc B.op).map (project F)), Category.assoc, right,
      Category.comp_id, Category.id_comp], right⟩

/-- This triangle already commutes in the marked slice, before localization. -/
theorem resolution_section :
    (resolution F).fromSlice ≫ (resolution F).toSlice = 𝟙 _ :=
  (exists_section F).choose_spec

/-- The opposite composite is strongly homotopic to the identity over
the base, using the very same section as in `resolution_section`. -/
theorem resolution_retraction :
    StronglyHomotopic ((resolution F).toSlice ≫ (resolution F).fromSlice) (𝟙 _) :=
  strong_retraction (image_fibrant (resolution F).diagram)
    (isCartesianFibrant_natural _ (cartesian (code F)))
    (resolution F).forward (resolution_section F)

/-- Derived maps between the enriched representatives of F and G
compare to marked maps between their Grothendieck constructions. -/
theorem mapping_weak :
    simplicialGeometricWeakEquivalences ((resolution F).mapping (resolution G)) :=
  (resolution F).weak (p := opFunctor.map (grothendieck G))
    (cartesian (code G)) (resolution G)

private theorem eval_post {S K : SSet.{u}} {A B C : MarkedSSetOver S}
    (a : K ⟶ (sharpMapOver A B : SSet.{u})) (g : B ⟶ C) :
    sharpTensorHomEquiv K A C (a ≫ MarkedSSet.sharpMapOverPostcomp A g) =
      sharpTensorHomEquiv K A B a ≫ g := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, sharpTensorHomEquiv_left, sharpTensorHomEquiv_left,
    sharpMapOverEquiv_comp_postcomp]

section Inputs

variable {X Y : SSet.{u+1}} {p : X ⟶ B} {q : Y ⟶ B}
  {F G} (c : Comparison p F) (d : Comparison q G)

/-- Compare directly with marked maps of the given input projections. -/
def inputMapping :=
  (resolution F).mapping (resolution G) ≫
    sharpMapOverPrecomp c.toDiagram _ ≫ MarkedSSet.sharpMapOverPostcomp _ d.fromDiagram

theorem inputMapping_weak :
    simplicialGeometricWeakEquivalences (inputMapping c d) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (mapping_weak F G)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).mp c.forward
          (opFunctor.map (grothendieck G)) (cartesian (code G))))
      (postcomp _ (isCartesianFibrant_natural _ (cartesian (code G)))
        (isCartesianFibrant_natural _ d.fib) d.fromDiagram d.backward))

/-- Evaluate an arbitrary family in the derived Hom of the two diagrams.
The resulting map out of the sharp tensor uses the chosen section at
the source and the projection at the target. The equality is in the slice. -/
theorem inputMapping_family {K : SSet.{u+1}}
    (a : K ⟶ MarkedSimplicialPresheafDiagram.diagramSharpMap
      (representative F).obj (representative G).obj) :
    sharpTensorHomEquiv K (source p c.fib) (source q d.fib)
        (a ≫ inputMapping c d) =
      ((sharpTensorBifunctor B.op).obj K).map (c.toDiagram ≫ (resolution F).fromSlice) ≫
        sharpTensorHomEquiv K (Enriched.Image (resolution F).diagram)
          (Enriched.Image (resolution G).diagram)
          (a ≫ (Enriched.unstraightening B.op).map
            (resolution F).diagram.obj (resolution G).diagram.obj) ≫
        (resolution G).toSlice ≫ d.fromDiagram := by
  simp only [inputMapping, Enriched.Resolution.mapping, ← Category.assoc]
  rw [eval_post, sharpTensorHomEquiv_comp_precomp, sharpTensorHomEquiv_comp_precomp,
    eval_post, Functor.map_comp]
  simp only [Category.assoc]

end Inputs

end RSTT.Grothendieck.Straightening.Canonical
