import CubicalReflection
import HigherToposTheory.Chapter2.JoyalNotRightProper
open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open TinyInterval.Derived
open scoped Simplicial

namespace CubicalPilot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev p : Δ[0] ⟶ (Δ[1] : SSet.{0}) := stdSimplex.δ 1
instance : InnerFibration p :=
  (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve 1) p).mpr inferInstance

theorem positive : ∃ c : Δ[0] ⟶ Locus.names p, c ≫ Locus.incl p = p := by
  rw [Locus.represents]
  have : IsIso (pullback.snd p p) := (IsPullback.of_hasPullback p p).isIso_snd_iso_of_mono
  exact isCartesianFibration_of_isIso (opFunctor.map _)

theorem negative : ¬IsCocartesianFibration p := by
  intro h
  let e := (stdSimplex.opIso ⦋1⦌).inv
  let y := (stdSimplex.opIso ⦋0⦌).inv
  obtain ⟨f,_,hf,_⟩ := h.2 e y (by
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.ext (by decide))
  let z := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) z
  have k := congrArg (fun t => stdSimplex.obj₀Equiv (n := 1) (opObjEquiv (X := Δ[1]) t)) hx
  let v := opObjEquiv ((f.app (op ⦋0⦌)) z)
  change stdSimplex.obj₀Equiv (p.app _ v) = (1 : Fin 2) at k
  have hv : v = stdSimplex.obj₀Equiv.symm (0 : Fin 1) := stdSimplex.obj₀Equiv.injective (by omega)
  rw [hv] at k
  have : (0 : Fin 2) = 1 := k
  exact (by decide : (0 : Fin 2) ≠ 1) this

theorem rejected : ¬∃ c, c ≫ Locus.incl p = 𝟙 _ := by
  intro h
  exact negative ((Locus.classify p
    (IsPullback.of_horiz_isIso (show CommSq (𝟙 _) p p (𝟙 _) from
      ⟨by rw [Category.id_comp,Category.comp_id]⟩))).mp h)

/-- The rejected family still satisfies the other two relative tests. -/
theorem relative : RSTT.Grothendieck.HornLifts.Relative (coherentNerve.map p) := by
  have u := coherentNerve_completeSegal_conditions_of_quasicategory (Δ[0] : SSet.{0})
  have v := coherentNerve_completeSegal_conditions_of_quasicategory (Δ[1] : SSet.{0})
  have h := coherentNerve_isReedyFibration_of_quasicategoryIsofibrations
    ((categoricalFibrations_iff_quasicategoryIsofibrations p).mp
      (categoricalFibrations_stdSimplex_of_quasicategory p))
  exact ⟨h,relativeHorizontalRestriction_innerHorn_rlp_monomorphisms h u.1 v.1,
    relativeHorizontalRestriction_coherentSource_rlp_monomorphisms h u v⟩

theorem horns {T : Cubes.{0}} (b : T ⟶ Locus.present.obj (Δ[1] : SSet.{0})) :
    (Requests.inner _ relative).test.passes b ∧ (Requests.rezk _ relative).test.passes b :=
  ⟨Requests.horns _ _ b, Requests.complete _ _ b⟩

theorem recognized : Selection.Chosen p p :=
  Selection.choose p p ((Selection.criterion p p).mp positive)

theorem excluded : ¬Selection.Chosen p (𝟙 _) :=
  fun h => rejected (Selection.recover p _ h)

theorem no_extensions : ¬HomotopicalAlgebra.trivialFibrations _
    (pullback.snd (Selection.project p) (Selection.base (𝟙 _))) :=
  fun h => rejected ((Selection.criterion p _).mpr h)

theorem keep_boundary {V W : Cubes.{0}} (i : V ⟶ W) [Mono i]
    (b : W ⟶ Locus.present.obj (Δ[0] : SSet.{0}).op)
    (a : V ⟶ Tiny.Witness 1 (Selection.display p))
    (e : a ≫ Selection.project p = i ≫ b ≫ Selection.base p) :
    ∃ t, i ≫ t = a ∧ t ≫ Selection.project p = b ≫ Selection.base p :=
  Selection.relative p p recognized i b a e

theorem generic :
    RSTT.Grothendieck.HornLifts.Relative (coherentNerve.map (pullback.snd p (Locus.incl p))) ∧
    Nonempty (RSTT.Grothendieck.HornLifts.Coherent (pullback.snd p (Locus.incl p))) :=
  Locus.relative p relative

universe u
variable {B : SSet.{u+1}} (F : B ⟶ catInfinity.{u})

theorem comparison :
    rowZero.map (restrict.map (Families.name F)) ≫ Families.row.hom =
      rowZero.map (inclusion.counit.app (coherentNerve.obj B)) ≫
        coherentNerveCompRowZeroIso.hom.app B ≫ F :=
  Families.row_roundtrip F

theorem reindex {X : SSet.{u+1}} (f : X ⟶ B) :
    Selection.Chosen (RSTT.Grothendieck.HornLifts.familyOf F).projection f := by
  let a := RSTT.Grothendieck.HornLifts.familyOf F
  have := a.inner
  exact (Selection.iff_cocartesian a.projection f).mpr ((a.restrict f).cocartesian)

end
end CubicalPilot
