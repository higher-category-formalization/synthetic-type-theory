import CategoryUniverse.Intrinsic
import CategoryUniverse.Criterion

/-! The classification theorem with codes built from coherent families
over a point. The internal comparison of classifiers respects the
ordinary small name of the displayed family. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Simplicial.Split.External Simplicial.Split.Parameter
open Simplicial.Families.Universe Simplicial.UniverseExtension
open Simplicial.DirectedUniverse.Inverse
namespace Intrinsic

theorem fibrant : Fib (terminalMap carrier.{u}) :=
  (CodesModel.closed _ complete.1.1).d.ok

theorem internal :
    Nonempty (equivalent (FlatCriterion.Internal.carrier fibrant.{u})
      (FlatCriterion.Internal.carrier (terminalFib catInfinity))
      (FlatCriterion.Internal.act _ _ classify)).Value := by
  apply (FlatCriterion.Internal.equivalent_iff _ _ _).mpr
  apply Detect.levelwise complete (Categories.complete catInfinity)
  exact SSet.categoricalEquivalences.of_postcomp _ (row catInfinity.{u}).hom
    (SSet.categoricalEquivalences.of_isIso _) realizes.categoricalEquivalences

def back : Hom codes.{u} carrier :=
  Native.read ((Reedy.present _).hom ≫ coherentNerve.map inverse.map ≫ (Reedy.present _).inv)

theorem read_back :
    rowZero.map (Reedy.map back.{u}) ≫ (row objects).hom =
      (row catInfinity).hom ≫ inverse.map := by
  unfold back
  rw [Native.read_map]
  unfold row
  rw [Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom,
    ← Category.assoc,← Functor.map_comp,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (rowZero.map (Reedy.present _).hom ≫ ·)
    (coherentNerveCompRowZeroIso.hom.naturality inverse.map)

variable {T : Double.{u+1}}
def rowName (k : Hom T carrier.{u}) := rowZero.map (Reedy.map k) ≫ (row objects).hom

theorem read_name (k : Hom T carrier.{u}) :
    Elements.code (classify.comp k) = rowName k ≫ label := by
  rw [rowName,Category.assoc,← read]
  rfl

theorem roundtrip (d : Hom T codes.{u}) :
    AreHomotopic (Elements.code (classify.comp (back.comp d))) (Elements.code d) := by
  rw [read_name, rowName]
  change AreHomotopic ((rowZero.map (Reedy.map d) ≫ rowZero.map (Reedy.map back)) ≫
    (row objects).hom ≫ label) (Elements.code d)
  rw [Category.assoc,← Category.assoc (rowZero.map (Reedy.map back)),read_back,Category.assoc,
    ← Category.assoc]
  simpa only [Elements.code,Category.assoc,Category.comp_id] using inverse.counit.comp_left (Elements.code d)

abbrev ordinary := SmallCodes.forget.comp classify.{u}

def terms (k : Hom T carrier.{u}) :
    Sec family.d.p (family.name.comp k) ≃ (Codes.el (ordinary.comp k)).Value :=
  SmallCodes.terms (classify.comp k)

variable (a : Hom T Codes.U.{u}) (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
open OrdinaryFamilies

include h in
theorem criterion :
    passes a ↔ ∃ k : Hom T carrier.{u}, Nonempty (Deformation a (ordinary.comp k)) := by
  rw [OrdinaryFamilies.criterion a h]
  constructor
  · rintro ⟨d,⟨e⟩⟩
    exact ⟨back.comp d,(determines a h d (classify.comp (back.comp d)) e).mpr (roundtrip d).symm⟩
  · rintro ⟨k,e⟩
    exact ⟨classify.comp k,e⟩

include h in
theorem determines (k l : Hom T carrier.{u}) (e : Deformation a (ordinary.comp k)) :
    Nonempty (Deformation a (ordinary.comp l)) ↔ AreHomotopic (rowName k) (rowName l) := by
  refine (OrdinaryFamilies.determines a h (classify.comp k) (classify.comp l) e).trans ?_
  rw [read_name,read_name]
  refine ⟨fun t => ?_,fun t => t.comp_right label⟩
  have r (j : Hom T carrier.{u}) :
      AreHomotopic ((rowName j ≫ label) ≫ inverse.map) (rowName j) := by
    simpa only [Category.assoc,Category.comp_id] using inverse.unit.comp_left (rowName j)
  exact (r k).symm.trans ((t.comp_right inverse.map).trans (r l))

end Intrinsic
end
end RSTT.CategoryUniverse
