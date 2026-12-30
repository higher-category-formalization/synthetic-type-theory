import SpaceBridge.Fibers

/-! Controlled universe descent for the generic straightening. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open Transfer.Double Families.Universe

theorem smallFiber (x : codes.{u} _⦋0⦌) :
    FunctorToTypes.Small.{u} (fiber family x) := by
  intro d
  let S := Tests.smallFamily.{u} tests
  let f := family.{u}
  let b := (SSet.const x : Δ[0] ⟶ codes.{u})
  let a := (pullback.fst f b).app d
  let r := (pullback.snd f b).app d
  have H := (Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback f b).app d)
  let k : (fiber family x).obj d → Σ i : (Δ[0] : SSet.{u+1}).obj d,
      S.Slot (m := d.unop.len) (n := 0) (b.app d i) :=
    fun z => ⟨r z, S.write _ (a z) (ConcreteCategory.congr_hom H.1 z)⟩
  apply small_of_injective.{u} (f := k)
  intro v w e
  refine H.2.1 v w ⟨?_,congrArg Sigma.fst e⟩
  let l : (Σ i : (Δ[0] : SSet.{u+1}).obj d,
      S.Slot (m := d.unop.len) (n := 0) (b.app d i)) → _ :=
    fun z => S.read (b.app d z.1) z.2
  have r' (z : (fiber family x).obj d) : l (k z) = a z :=
    S.read_write _ _ (ConcreteCategory.congr_hom H.1 z)
  exact (r' v).symm.trans ((congrArg l e).trans (r' w))

theorem smallRange :
    Subcomplex.range (straight family.{u}) ≤ essSmallSpaces.{u} := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨x⟩
  exact ⟨fiber family x, smallFiber x, fiberKan family_left x,
    straight_fiber _ x family_left⟩

abbrev smallDiagram := Subcomplex.lift _ smallRange.{u}

/-- Descend one universe, retaining the classifying diagram up to a
single equivalence in the entire diagram category. -/
theorem decode_exists : ∃ D : codes.{u} ⟶ spaces.{u},
    AreHomotopic (L.map D ≫ spacesValueUniverseLift) (straight family) := by
  let j := spacesValueUniverseLiftToEssSmall.{u}
  let : (L.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).mpr inferInstance
  obtain ⟨g,_,hg⟩ := (categoricalEquivalences_iff_exists_inverse j).mp
    categoricalEquivalences_spacesValueUniverseLiftToEssSmall
  let f := smallDiagram.{u}
  let F := fullyFaithfulSSetULift.{u+1,u+2}
  refine ⟨F.preimage (f ≫ g),?_⟩
  have h := AreHomotopic.comp_right essSmallSpaces.{u}.ι
    (AreHomotopic.comp_left f ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).mpr hg))
  rw [Category.comp_id,Category.assoc,Category.assoc,spacesValueUniverseLiftToEssSmall_ι] at h
  rw [F.map_preimage,Category.assoc]
  exact h.trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).mpr
    (congrArg functionSpaceIsoClass (Subcomplex.lift_ι _ smallRange)))

def decodeSpaces := Classical.choose decode_exists.{u}

theorem decode_diagram :
    AreHomotopic (L.map decodeSpaces.{u} ≫ spacesValueUniverseLift) (straight family) :=
  Classical.choose_spec decode_exists

end
end RSTT.Simplicial.SpaceBridge
