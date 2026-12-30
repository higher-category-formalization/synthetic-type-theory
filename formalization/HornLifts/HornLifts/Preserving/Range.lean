import HornLifts.Preserving.Enlargement

/-! The vertex test computes the entire enriched hom after lifting the universe. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

private theorem up_range {A D : SSet.{u}} {j : A ⟶ D}
    (R : SSet.uliftFunctor.{u+1,u}.obj D _⦋0⦌ → Prop)
    (w : Subcomplex.range j = vertexSpannedSubcomplex (fun k => R (ULift.up k))) :
    Subcomplex.range (SSet.uliftFunctor.{u+1,u}.map j) = vertexSpannedSubcomplex R := by
  ext n k
  obtain ⟨k⟩ := k
  change (∃ a : ULift (A.obj n), ULift.up (j.app n a.down) = ULift.up k) ↔
    k ∈ (vertexSpannedSubcomplex (X := D) (fun v => R (ULift.up v))).obj n
  rw [← w]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.down,congrArg ULift.down h⟩
  · rintro ⟨a,rfl⟩
    exact ⟨ULift.up a,rfl⟩

theorem enlarged_range (P Q : families B) :
    Subcomplex.range ((enlarge B).map P Q) =
      vertexSpannedSubcomplex (Carries ((enlarge B).obj P) ((enlarge B).obj Q)) :=
  up_range (j := includeMaps (show Family B from P).cart (show Family B from Q).cart)
    (Carries ((enlarge B).obj P) ((enlarge B).obj Q)) (map_range _ _)

instance enlarged_mono (P Q : families B) : Mono ((enlarge B).map P Q) := by
  change Mono (SSet.uliftFunctor.{u+1,u}.map
    (includeMaps (show Family B from P).cart (show Family B from Q).cart))
  infer_instance

end RSTT.Grothendieck.HornLifts.Diagrams
