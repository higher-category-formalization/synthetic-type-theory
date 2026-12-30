import GrothAction

/-! Evaluate the action of a transformation in the literal target fiber.
The computation uses the chosen HCFP prism. The comparison with the
interpretation of the §8 term is a homotopy in that same fiber. -/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.Simplicial.GrothPoint
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

variable {B T : SSet.{u+1}} (F G : B ⟶ spaces.{u}) (x : B _⦋0⦌)

/-- The value of the diagram at the specified object of the index. -/
abbrev fiber (G : B ⟶ spaces.{u}) (x : B _⦋0⦌) :=
  pullback pointedSpacesProjection (SSet.const (X := Δ[0]) (G.app (op ⦋0⦌) x))

/-- A vertex in the strict fiber determines a point of the source total space. -/
def totalPoint (z : (fiber F x) _⦋0⦌) :
    (Δ[0] : SSet.{u+1}) ⟶ pullback pointedSpacesProjection F :=
  pullback.lift
    (SSet.const z ≫ pullback.fst pointedSpacesProjection
      (SSet.const (X := Δ[0]) (F.app (op ⦋0⦌) x)))
    (SSet.const x) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const, SSet.const_comp])

theorem totalPoint_over (z : (fiber F x) _⦋0⦌) :
    totalPoint F x z ≫ diagramSourceProjection pointedSpacesProjection F = SSet.const x := by
  rw [totalPoint, diagramSourceProjection, pullback.lift_snd]

variable (v : (Δ[0] : SSet.{u+1}) ⟶ pullback pointedSpacesProjection F)
  (hv : v ≫ diagramSourceProjection pointedSpacesProjection F = SSet.const x)

include hv in
theorem target :
    v ≫ diagramSourceProjection pointedSpacesProjection F ≫ G =
      SSet.const (G.app (op ⦋0⦌) x) := by
  rw [← Category.assoc, hv, SSet.const_comp]

/-- Read an arbitrary section at the given input, retaining the base vertex. -/
def readPoint :
    sectionSpace pointedSpacesProjection (diagramSourceProjection pointedSpacesProjection F ≫ G) ⟶
      fiber G x :=
  pointSectionEvaluation pointedSpacesProjection (diagramSourceProjection pointedSpacesProjection F ≫ G) v ≫
    eqToHom (congrArg (fun d : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} =>
      pullback pointedSpacesProjection d) (target F G x v hv))

/-- Evaluation sends the entire right mapping space into the value of G at x. -/
def evaluate : diagramRightMappingSpace F G ⟶ fiber G x :=
  diagramRightMappingToSections pointedSpacesProjection F G leftFibrations_pointedSpacesProjection ≫
    readPoint F G x v hv

/-- The component of a transformation applied to an input vertex of F(x). -/
def component (z : (fiber F x) _⦋0⦌) : diagramRightMappingSpace F G ⟶ fiber G x :=
  evaluate F G x (totalPoint F x z) (totalPoint_over F x z)

/-- The final endpoint of HCFP's universal lift, restricted at v and along q. -/
def terminalAt (q : T ⟶ diagramRightMappingSpace F G) :
    T ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
  CartesianMonoidalCategory.lift (SSet.const (X := T) (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
    v ▷ T ≫ (pullback pointedSpacesProjection F ◁ q) ≫
      uncurry (SSet.ι₁ ≫ diagramRightMappingPrismLift pointedSpacesProjection F G
        leftFibrations_pointedSpacesProjection)

theorem family (q : T ⟶ diagramRightMappingSpace F G) :
    q ≫ evaluate F G x v hv ≫
      pullback.fst pointedSpacesProjection (SSet.const (X := Δ[0]) (G.app (op ⦋0⦌) x)) =
      terminalAt F G v q := by
  rw [evaluate, Category.assoc, readPoint, Category.assoc,
    pullback_fst_after_point_cast pointedSpacesProjection (target F G x v hv)]
  exact diagramRightMappingToSections_atPoint pointedSpacesProjection F G
    leftFibrations_pointedSpacesProjection q v

/-- A transformation vertex acts by the endpoint of the lifted prism at that vertex. -/
theorem vertex (q : (diagramRightMappingSpace F G) _⦋0⦌) :
    (pullback.fst pointedSpacesProjection (SSet.const (X := Δ[0]) (G.app (op ⦋0⦌) x))).app
      (op ⦋0⦌) ((evaluate F G x v hv).app (op ⦋0⦌) q) =
    SSet.yonedaEquiv (terminalAt F G v (SSet.const (X := Δ[0]) q)) := by
  rw [← family F G x v hv, ← Category.assoc, SSet.const_comp, SSet.const_comp,
    SSet.yonedaEquiv_const]

section Interpretation
open SpaceBridge SpaceBridge.Transport Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split

/-- Comparison before passing to homotopy classes, with codomain G(x). -/
theorem interpreted_at (a b : Hom (context B) Spaces.{u})
    (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces) :
    Nonempty (SSet.Homotopy (evaluate F G x v hv)
      (GrothAction.interpreted a b F G ha hb ≫ readPoint F G x v hv)) := by
  obtain ⟨h⟩ := GrothAction.original a b F G ha hb
  exact ⟨SSet.RelativeMorphism.Homotopy.postcomp h
    (SSet.RelativeMorphism.botEquiv.symm (readPoint F G x v hv))
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩

end Interpretation

section Presheaves

variable {A : SSet.{u}} (a : A _⦋0⦌)
  (P : SSet.uliftFunctor.{u+1,u}.obj A.op ⟶ spaces.{u})

/-- Use the literal identity in the printed slice as the input, over the original index. -/
def identityPoint : (Δ[0] : SSet.{u+1}) ⟶ pullback pointedSpacesProjection (printedYonedaPresheaf a) :=
  printedYonedaStrictIdentity a ≫ printedYonedaStrictToPullback a

theorem identityPoint_over :
    identityPoint a ≫ diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf a) =
      SSet.const (printedYonedaEvaluationVertex a) := by
  rw [identityPoint, diagramSourceProjection, Category.assoc,
    printedYonedaStrictToPullback_projection, printedYonedaStrictIdentity_projection]

/-- Evaluation on transformations from the printed representable to any presheaf. -/
def yoneda :
    diagramRightMappingSpace (printedYonedaPresheaf a) P ⟶ fiber P (printedYonedaEvaluationVertex a) :=
  evaluate (printedYonedaPresheaf a) P (printedYonedaEvaluationVertex a)
    (identityPoint a) (identityPoint_over a)

theorem yoneda_vertex (q : (diagramRightMappingSpace (printedYonedaPresheaf a) P) _⦋0⦌) :
    (pullback.fst pointedSpacesProjection
      (SSet.const (X := Δ[0]) (P.app (op ⦋0⦌) (printedYonedaEvaluationVertex a)))).app
      (op ⦋0⦌) ((yoneda a P).app (op ⦋0⦌) q) =
    SSet.yonedaEquiv
      (terminalAt (printedYonedaPresheaf a) P (identityPoint a) (SSet.const (X := Δ[0]) q)) :=
  vertex (printedYonedaPresheaf a) P (printedYonedaEvaluationVertex a)
    (identityPoint a) (identityPoint_over a) q

end Presheaves
end
end RSTT.Simplicial.GrothPoint
