import UniverseExtension.ReedyEquivalence
import UniverseExtension.Small

/-! The classifier of small trivial Reedy fibrations is itself contractible. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Raise a representable boundary into the level of the fibers.
The raised map is mono since it lifts against every trivial fibration. -/
theorem mono_wall (m n : ℕ) : Mono (map (grow.{u} (boundaryMap m n))) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  let i := grow.{u} (boundaryMap m n)
  change (monomorphisms _) (map i)
  rw [← c.cof, ← trivialFibrations_llp]
  intro U V b hb
  have hb' := ((trivialFibrations _).arrow_mk_iso_iff (Split.arrowIso b)).mpr hb
  apply (HasLiftingProperty.iff_of_arrow_iso_right (map i) (Split.arrowIso b)).mp
  exact (Split.lifting i _).mp (changeSource (growComparison _) _
    (((rectangleTest _).mpr ((c.triv _).mp hb')) m n))

theorem canExtend_wall (m n : ℕ) :
    CanExtend.{u} walls (boundaryMap m n) := by
  intro X p hp
  have := mono_wall.{u} m n
  obtain ⟨D,q,hq,F⟩ := extend_rectangle (grow (boundaryMap m n)) p ((walls_iff _).mp hp)
  exact ⟨D,q,(walls_iff _).mpr hq,F⟩

theorem wall_code_lifts : RectangleTest (unique (Tests.codes.{u} walls)) :=
  fun m n => lift_codes (wallImage m n) (canExtend_wall m n)

theorem trivial_codes :
    IsReedyTrivialFibration (map (terminalMap (Tests.codes.{u} walls))) := by
  let X := Tests.codes.{u} walls
  let c : Comparison (terminalMap X) (Families.unique X) :=
    ⟨⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩,
     ⟨Families.unique _,⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩,fun _ => by rfl,fun _ => rfl⟩,fun _ => rfl⟩
  exact (rectangleTest _).mp fun m n => (c.lifts _).mpr (wall_code_lifts m n)

end
end RSTT.Simplicial.UniverseExtension
