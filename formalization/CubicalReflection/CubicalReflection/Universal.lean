import CubicalReflection.Selector
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps

/-! Transport the three displays to the actual universal cocartesian
family and to all its base changes. -/
open CategoryTheory Limits Opposite HomotopicalAlgebra
open SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace TinyInterval.Derived.Families
open RSTT.Grothendieck.HornLifts
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

abbrev nerve (B : SSet.{u}) := embed.obj (coherentNerve.obj B)

section Fixed
variable {B : SSet.{u}} (a : Family B) (h : Relative (coherentNerve.map a.projection))

def conditions (h : Relative (coherentNerve.map a.projection)) : Tests (nerve B) :=
  letI := a.inner
  Requests.three a.projection h

theorem accepts (h : Relative (coherentNerve.map a.projection))
    {X : Cubes.{u}} (b : X ⟶ nerve B) : (conditions a h).filter.accepts b := by
  have := a.inner
  exact (Requests.accepts _ h b).mpr (Requests.localPass _ a.cocartesian b)

theorem all_names (h : Relative (coherentNerve.map a.projection)) :
    IsIso (conditions a h).filter.incl := by
  have := a.inner
  exact Requests.isIso _ h a.cocartesian

def original (h : Relative (coherentNerve.map a.projection)) :
    restrict.obj (conditions a h).filter.obj ≅ coherentNerve.obj B :=
  letI := a.inner
  Requests.restrictionIso _ h a.cocartesian

theorem lifted (h : Relative (coherentNerve.map a.projection))
    {X : Cubes.{u}} (b : X ⟶ nerve B) :
    trivialFibrations _ (pullback.snd (Tiny.witness 1 (conditions a h).localLifts.display) b) :=
  (conditions a h).coherent_relative b (accepts _ h b)

theorem cube_fibrant [B.Quasicategory] : IsFibrant (nerve B) := by
  have fib := (coherentNerve_completeSegal_conditions_of_quasicategory B).1.1
  have : IsFibrant (coherentNerve.obj B) :=
    (isFibrant_iff_of_isTerminal (terminal.from _) terminalIsTerminal).mpr
      ((fib_iff _).mpr ((isReedyFibration_iff_isReedyFibrant_of_isTerminal
        terminalIsTerminal _).mpr fib))
  exact preserve_fibrant inclusion_quillen _

theorem fibrant [B.Quasicategory] (h : Relative (coherentNerve.map a.projection)) :
    IsFibrant (conditions a h).filter.obj := by
  have := cube_fibrant (B := B)
  exact (conditions a h).filter.fibrant

theorem local_base (h : Relative (coherentNerve.map a.projection)) :
    IsIso (inclusion.unit.app (conditions a h).filter.obj) := by
  have := all_names a h
  have : IsIso inclusion.{u}.counit := NatIso.isIso_of_isIso_app _
  have := inclusion.{u}.fullyFaithfulROfIsIsoCounit.full
  have := inclusion.{u}.fullyFaithfulROfIsIsoCounit.faithful
  exact inclusion.isIso_unit_app_of_iso (X := coherentNerve.obj B)
    (asIso (conditions a h).filter.incl)

theorem on_reflection (h : Relative (coherentNerve.map a.projection))
    {X : Cubes.{u}} (R : Resolution X) (b : X ⟶ nerve B)
    (b' : R.target ⟶ embed.obj (restrict.obj (nerve B)))
    (e : R.unit ≫ b' = b ≫ inclusion.unit.app _) :
    (conditions a h).filter.image.accepts b' :=
  ((conditions a h).reflected R b b' e).mpr
    (((conditions a h).classification _).mp (accepts _ _ _))

end Fixed

variable {B : SSet.{u+1}} (F : B ⟶ catInfinity.{u})

def along := conditions (familyOf F) (universal_relative F)

abbrev tests := along (𝟙 catInfinity.{u})

/-- The classifier for an already universal family, including the
actual cubical inclusion of accepted names. -/
abbrev classifier := tests.{u}.filter

theorem iso : IsIso classifier.{u}.incl := all_names _ (universal_relative (𝟙 _))

def comparison : restrict.obj classifier.{u}.obj ≅ coherentNerve.obj catInfinity.{u} :=
  original _ (universal_relative (𝟙 _))

theorem pullback :
    IsPullback (embed.map (coherentNerve.map (toUniversal F)))
      (embed.map (coherentNerve.map (familyOf F).projection))
      (embed.map (coherentNerve.map universal.{u}.projection))
      (embed.map (coherentNerve.map F)) :=
  (nerve_square F).map embed

theorem along_passes {X : Cubes.{u+1}} (b : X ⟶ nerve B) :
    (along F).filter.accepts b := accepts _ (universal_relative F) b

theorem selection {X : Cubes.{u+1}} (b : X ⟶ nerve B) :
    trivialFibrations _ (Limits.pullback.snd (Tiny.witness 1 (along F).localLifts.display) b) :=
  lifted _ (universal_relative F) b

/-- For arbitrary cubical parameters, the extension by the universal
family is tested on the full simplicial restriction. -/
theorem relative {X : Cubes.{u+1}} (b : X ⟶ classifier.{u}.obj) :
    Relative (Limits.pullback.snd (coherentNerve.map universal.{u}.projection)
      (restrict.map b ≫ comparison.hom)) :=
  (universal_relative (𝟙 _)).pull (.of_hasPullback _ _)

/-- Transport completeness by pulling the identity display back along
the identity, using its alternative pullback vertex. -/
theorem transport {X Y : Simplices.{u}} (e : X ≅ Y) (h : IsCompleteSegalSpaceSpec Y) :
    IsCompleteSegalSpaceSpec X := by
  have sq : IsPullback e.hom e.hom (𝟙 Y) (𝟙 Y) := IsPullback.of_horiz_isIso ⟨rfl⟩
  exact isCompleteSegalSpaceSpec_of_isPullback sq (isReedyFibration_of_isIso _) h h h

theorem complete :
    IsCompleteSegalSpaceSpec (restrict.obj classifier.{u}.obj) :=
  transport comparison (coherentNerve_completeSegal_conditions_of_quasicategory _)

def row : rowZero.obj (restrict.obj classifier.{u}.obj) ≅ catInfinity.{u} :=
  rowZero.mapIso comparison ≪≫ coherentNerveCompRowZeroIso.app _

/-- Every represented name uses the actual cubical inclusion. -/
def name : nerve B ⟶ classifier.{u}.obj :=
  letI := iso.{u}
  embed.map (coherentNerve.map F) ≫ inv classifier.incl

theorem underlying : name F ≫ classifier.{u}.incl = embed.map (coherentNerve.map F) := by
  have := iso.{u}
  unfold name
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem represents :
    IsPullback (embed.map (coherentNerve.map (toUniversal F)))
      (embed.map (coherentNerve.map (familyOf F).projection))
      (embed.map (coherentNerve.map universal.{u}.projection))
      (name F ≫ classifier.incl) := by
  rw [underlying]
  exact pullback F

/-- In particular the zero-variable test is accompanied by completeness
of the actual fibers, even over a non-quasicategory. -/
theorem fiber (b : Δ[0] ⟶ B) :
    IsCompleteSegalSpaceSpec (coherentNerve.obj
      (Limits.pullback (familyOf F).projection b)) :=
  (category_family (((familyOf F).restrict b).cocartesian)).1

theorem fiber_square (b : Δ[0] ⟶ B) :
    IsPullback (coherentNerve.map (Limits.pullback.fst (familyOf F).projection b))
      (coherentNerve.map (Limits.pullback.snd (familyOf F).projection b))
      (coherentNerve.map (familyOf F).projection) (coherentNerve.map b) :=
  nerve_pullback (.of_hasPullback _ _)

/-- Reading a represented name back along the two comparison maps
recovers the original functor. -/
theorem roundtrip :
    restrict.map (name F) ≫ comparison.hom =
      inclusion.counit.app (coherentNerve.obj B) ≫ coherentNerve.map F := by
  change _ ≫ restrict.map classifier.incl ≫ inclusion.counit.app _ = _
  rw [← Category.assoc,← Functor.map_comp,underlying]
  exact inclusion.counit.naturality (coherentNerve.map F)

theorem row_roundtrip :
    rowZero.map (restrict.map (name F)) ≫ row.hom =
      rowZero.map (inclusion.counit.app (coherentNerve.obj B)) ≫
        coherentNerveCompRowZeroIso.hom.app B ≫ F := by
  change _ ≫ rowZero.map comparison.hom ≫ coherentNerveCompRowZeroIso.hom.app _ = _
  rw [← Category.assoc,← Functor.map_comp,roundtrip,Functor.map_comp,Category.assoc]
  exact congrArg (_ ≫ ·) (coherentNerveCompRowZeroIso.hom.naturality F)

end
end TinyInterval.Derived.Families
