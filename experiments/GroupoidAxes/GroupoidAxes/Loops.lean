import GroupoidAxes.Restriction
import HigherFin.Groups

/-!
# The classifying diagram of a group with nontrivial loops

The nerve of the one-object groupoid of permutations of two letters has
a nonidentity endomorphism in its homotopy category. The example uses
actual strict retractions, so the loop survives on both axes and on the
diagonal before any fibrant replacement.
-/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open RSTT.RezkComparison RSTT.Simplicial.Transfer.Reedy RSTT.YonedaBridge
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.RezkComparison.GroupoidAxes
noncomputable section
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
variable {X Y : BisimplicialSet.{u}}

open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.Higher
namespace Example

variable (G : Type u) [Groupoid.{u} G]

theorem group (G : Type u) [Groupoid.{u} G] : GroupoidalCSS (diagram G) :=
  let : (nerve G).KanComplex := kan G
  Coherent.groupoidal (nerve G)

theorem discrete : Groupoidal.DiscreteTest (diagram G) :=
  (Groupoidal.theorem1010 (complete G).1.1).mpr (group G)

/-- This is the same zero column used in the geometric comparison. -/
theorem vertical_loop {x : G} {f g : x ⟶ x} (hne : f ≠ g) :
    hasLoop (Axes.objects (diagram G)) :=
  detects G (zeroIso G).inv (zeroIso G).hom (zeroIso G).inv_hom_id hne

theorem horizontal_loop {x : G} {f g : x ⟶ x} (hne : f ≠ g) :
    hasLoop (rowZero.obj (diagram G)) :=
  let r := Coherent.row (nerve G)
  detects G r.inv r.hom r.inv_hom_id hne

theorem diagonal_loop {x : G} {f g : x ⟶ x} (hne : f ≠ g) :
    hasLoop (Axes.diag (diagram G)) :=
  detects G (Coherent.embed (nerve G)) (Coherent.project (nerve G))
    (Coherent.retract (nerve G)) hne

abbrev W := diagram BG

/-- Rezk discreteness does not impose 0-truncation. Both axes are Kan
and both have a nonidentity endomorphism in the homotopy category. -/
theorem permutation_space :
    Groupoidal.DiscreteTest W ∧ GroupoidalCSS W ∧
    (Axes.objects W).KanComplex ∧ hasLoop (Axes.objects W) ∧
    (rowZero.obj W).KanComplex ∧ hasLoop (rowZero.obj W) ∧
    hasLoop (Axes.diag W) ∧
    simplicialGeometricWeakEquivalences (Axes.vertical W) ∧
    simplicialGeometricWeakEquivalences (Axes.horizontal W) := by
  have hc := group BG
  let v := zeroIso BG
  let r := Coherent.row (nerve BG)
  exact ⟨discrete BG,hc,verticalKan hc,permutation v.inv v.hom v.inv_hom_id,
    horizontalKan hc,permutation r.inv r.hom r.inv_hom_id,
    permutation (Coherent.embed _) (Coherent.project _) (Coherent.retract _),
    GroupoidAxes.vertical hc,GroupoidAxes.horizontal hc⟩

end Example
end
end RSTT.RezkComparison.GroupoidAxes
