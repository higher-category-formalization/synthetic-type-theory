import HornLifts.Universal
import Straightening.Geometry

/-! # From a Cartesian classifier to an actual covariant family -/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open Straightening (Comparison)
set_option backward.isDefEq.respectTransparency false

section Large

variable {B X Y : SSet.{u+1}} {p : X ⟶ B} {q : Y ⟶ B} {F : B ⟶ catInfinity.{u}}

def between (c : Comparison p F) (d : Comparison q F) : MapOver p q :=
  opposite c.fib d.fib (c.toDiagram ≫ d.fromDiagram)

theorem between_equivalence (c : Comparison p F) (d : Comparison q F) :
    SimplicialMap.IsCategoricalEquivalence (between c d).hom := by
  apply (MapOver.marked_iff c.fib d.fib (between c d)).mp
  rw [between, Equiv.symm_apply_apply]
  exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _ c.forward d.backward

end Large

variable {S E T X : SSet.{u}} {p : E ⟶ S.op} {q : X ⟶ T}
  {F : Straightening.lift.obj S ⟶ catInfinity.{u}}

/-- Return from the Cartesian presentation using the actual double-opposite counit. -/
def covariantProjection (p : E ⟶ S.op) : E.op ⟶ S :=
  opFunctor.map p ≫ (opFunctorCompOpFunctorIso.app S).hom

theorem covariant_square (p : E ⟶ S.op) :
    IsPullback (opFunctorCompOpFunctorIso.app E).hom
      (opFunctor.map (covariantProjection p)) p (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Construction.opposite p⟩

theorem covariant_classifies (h : ClassifiesCartesianFibration p (Diagram.code F)) :
    ClassifiesCocartesianFibration (covariantProjection p) F := by
  have h' := h.of_isPullback (covariant_square p)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h'
  exact ⟨h'.1, h'⟩

theorem compare_covariant (h : ClassifiesCartesianFibration p (Diagram.code F)) :
    Nonempty (Comparison (Straightening.lift.map (covariantProjection p)) F) :=
  (Straightening.small_iff (covariant_classifies h).1 F).mpr (covariant_classifies h)

theorem present_covariant (h : ClassifiesCartesianFibration p (Diagram.code F)) :
    Nonempty (Presents (Straightening.lift.map (covariantProjection p)) F) :=
  (compare_covariant h).map present

theorem compare_restriction (h : ClassifiesCartesianFibration p (Diagram.code F))
    {a : X ⟶ E.op} {k : T ⟶ S} (s : IsPullback a q (covariantProjection p) k) :
    Nonempty (Comparison (Straightening.lift.map q) (Straightening.lift.map k ≫ F)) := by
  have hq := (covariant_classifies h).of_isPullback s
  exact (Straightening.small_iff hq.1 _).mpr hq

/-- Compare the actual base-changed total space with the covariant
projection classified by the reindexed diagram. -/
theorem compare_reindexed (h : ClassifiesCartesianFibration p (Diagram.code F))
    {a : X ⟶ E.op} {k : T ⟶ S} (s : IsPullback a q (covariantProjection p) k)
    {Z : SSet.{u}} {r : Z ⟶ T.op}
    (d : ClassifiesCartesianFibration r (Diagram.code (Straightening.lift.map k ≫ F))) :
    ∃ f : MapOver (Straightening.lift.map q) (Straightening.lift.map (covariantProjection r)),
      SimplicialMap.IsCategoricalEquivalence f.hom :=
  let c := (compare_restriction h s).some
  let c' := (compare_covariant d).some
  ⟨between c c', between_equivalence c c'⟩

end RSTT.Grothendieck.HornLifts
