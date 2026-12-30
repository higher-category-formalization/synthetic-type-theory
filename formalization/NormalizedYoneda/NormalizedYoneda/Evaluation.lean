import NormalizedYoneda.Return

/-!
# The comparison and the evaluated right mapping spaces

A single comparison lives over the product, before any x or G is
specified. The test of a map on an entire right mapping space uses a
lift of the usual right mapping prism in the twisted family starting
at the identity. There is no choice of a weak equivalence of abstract
mapping spaces in this test.
-/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer TwistedTransfer.Laws RSTT.Simplicial Corepresentation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
open SSet HigherToposTheory.WeakExponentialLimit RSTT.Simplicial.SpaceBridge
open NaturalYoneda (P small up eval)
variable (A : SSet.{u})


structure Comparison where
  map : T A ⟶ D A
  atUnit : ∀ x : A _⦋0⦌, Normalized x (identity A x ≫ readT A map)

theorem exists_comparison [A.Quasicategory] : Nonempty (Comparison A) := by
  obtain ⟨m,d,h,u⟩ := chosen A
  exact ⟨m,fun x => normalizedWith x (universal (J A)) h (u x)⟩

variable {A} (M : Comparison A) (x : A _⦋0⦌)
  (G : (small A).op ⟶ spaces.{u})

abbrev Row := Match (left A).hom (row A x) (fixed x) (identity A x)

theorem row_exists [A.Quasicategory] : Nonempty (Row x) :=
  exists_match (left_fibration A) (identity_over x)

abbrev F := Over.mk (fixedSourceArrowsTarget (fixed x))
abbrev Y := Over.mk (pullback.snd pointedSpacesProjection (evaluation x))
abbrev X := (Over.pullback (row A x)).obj (left A)

def value (m : T A ⟶ D A) : X x ⟶ Y x :=
  let u := pullback.fst (left A).hom (row A x)
  have w : (u ≫ readT A m) ≫ pointedSpacesProjection = (X x).hom ≫ evaluation x := by
    rw [Category.assoc,readT_over,← Category.assoc u]
    unfold u
    rw [pullback.condition,Category.assoc,row_value]
    rfl
  Over.homMk (pullback.lift _ _ w) (pullback.lift_snd _ _ _)

abbrev down := pullback.fst pointedSpacesProjection (evaluation x)

theorem value_read (m : T A ⟶ D A) :
    (value x m).left ≫ down x = pullback.fst (left A).hom (row A x) ≫ readT A m :=
  pullback.lift_fst _ _ _

theorem pushTransport (B : Row x) :
    Motion pointedSpacesProjection (path (fixed x) ≫ evaluation x)
      (startAt (identity A x ≫ readT A M.map)) ((B.map ≫ value x M.map).left ≫ down x) := by
  have h := push (readT_over A M.map) B.transport
  erw [Category.assoc,row_value] at h
  rw [Over.comp_left,Category.assoc B.map.left,value_read]
  simpa only [startAt,Category.assoc] using h

include M in
def rowAction (B : Row x) : Match pointedSpacesProjection (evaluation x) (fixed x) (unitPoint x) := by
  have v := TwistedTransfer.Laws.change
    (SSet.stdSimplex.isTerminalObj₀.from (fixedSourceArrows (fixed x))) (M.atUnit x)
  simp only [whiskerRight_fst_assoc,Category.assoc] at v
  exact ⟨B.map ≫ value x M.map,
    prepend leftFibrations_pointedSpacesProjection v (pushTransport M x B)⟩

include M in
abbrev result (B : Row x) : diagramRightMappingSpace (source x) G ⟶
    GrothPoint.fiber G (printedYonedaEvaluationVertex x) :=
  (rowAction M x B).component _ (at_index G (printedYonedaEvaluationVertex x))

theorem atIdentity (B : Row x) :
    Nonempty (SSet.Homotopy (result M x G B) (GrothPoint.yoneda x G)) :=
  (rowAction M x B).agrees _ (at_index G (printedYonedaEvaluationVertex x))
    leftFibrations_pointedSpacesProjection
    (point_motion _ _ _ _ (GrothPoint.identityPoint_over x))


theorem atIdentity_weak [A.Quasicategory] (B : Row x) :
    simplicialGeometricWeakEquivalences (result M x G B) :=
  Simplicial.DiagramTransport.homotopic_weak (atIdentity M x G B)
    (BiEvaluation.point_weak x G)


end
end RSTT.NormalizedYoneda
