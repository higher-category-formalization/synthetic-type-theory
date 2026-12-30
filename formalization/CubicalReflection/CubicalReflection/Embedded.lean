import CubicalReflection.Arrow
import CubicalReflection.Universal

/-! A represented name is tested on the original simplicial base. -/
open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace TinyInterval.Derived.Locus
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

abbrev present : SSet.{u} ⥤ Cubes.{u} := coherentNerve ⋙ embed
abbrev recover : Cubes.{u} ⥤ SSet.{u} := restrict ⋙ rowZero

def counit (A : SSet.{u}) : recover.obj (present.obj A) ≅ A :=
  rowZero.mapIso (asIso (inclusion.counit.app (coherentNerve.obj A))) ≪≫
    coherentNerveCompRowZeroIso.app A

theorem natural {A B : SSet.{u}} (f : A ⟶ B) :
    recover.map (present.map f) ≫ (counit B).hom = (counit A).hom ≫ f := by
  have r : restrict.map (present.map f) ≫ inclusion.counit.app (coherentNerve.obj B) =
      inclusion.counit.app (coherentNerve.obj A) ≫ coherentNerve.map f :=
    inclusion.counit.naturality (coherentNerve.map f)
  change rowZero.map (restrict.map (present.map f)) ≫
    rowZero.map (inclusion.counit.app (coherentNerve.obj B)) ≫
      coherentNerveCompRowZeroIso.hom.app B =
    (rowZero.map (inclusion.counit.app (coherentNerve.obj A)) ≫
      coherentNerveCompRowZeroIso.hom.app A) ≫ f
  rw [← Category.assoc, ← rowZero.map_comp,r,rowZero.map_comp,
      Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (coherentNerveCompRowZeroIso.hom.naturality f)

variable {E B X : SSet.{u}} (p : E ⟶ B)
instance : Mono (display p) := by
  let : PreservesLimits coherentNerve.{u} :=
    LeanFormalizations.CompleteSegalSpaces.coherentNerveAdjunction.rightAdjoint_preservesLimits
  unfold display
  infer_instance

theorem embedded (f : X ⟶ B) :
    (∃ c : present.obj X ⟶ present.obj (names p), c ≫ display p = present.map f) ↔
    (∃ c : X ⟶ names p, c ≫ incl p = f) := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨(counit X).inv ≫ recover.map a ≫ (counit (names p)).hom, ?_⟩
    change a ≫ present.map (incl p) = present.map f at h
    rw [Category.assoc,Category.assoc,← natural,← Category.assoc (recover.map a),
       ← recover.map_comp,h,natural,Iso.inv_hom_id_assoc]
  · rintro ⟨a,rfl⟩
    exact ⟨present.map a,(present.map_comp _ _).symm⟩

theorem pull [InnerFibration p] (f : X ⟶ B) :
    (∃ c : present.obj X ⟶ present.obj (names p), c ≫ display p = present.map f) ↔
    IsCocartesianFibration (pullback.snd p f) :=
  (embedded p f).trans (represents p f)

/-- If the input has relative inner horn and completeness tests, the
generic passing family retains them and has coherent local choices. -/
theorem relative [InnerFibration p]
    (h : RSTT.Grothendieck.HornLifts.Relative (coherentNerve.map p)) :
    RSTT.Grothendieck.HornLifts.Relative (coherentNerve.map (pullback.snd p (incl p))) ∧
      Nonempty (RSTT.Grothendieck.HornLifts.Coherent (pullback.snd p (incl p))) :=
  ⟨h.pull (RSTT.Grothendieck.HornLifts.nerve_pullback (.of_hasPullback p (incl p))),
    RSTT.Grothendieck.HornLifts.coherent_iff.mpr (generic p)⟩

end
end TinyInterval.Derived.Locus
