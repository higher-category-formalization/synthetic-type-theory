import CategoryUniverse.Exponential
import HornLifts.Universal

/-! The universal displayed family and its pullbacks in the split model. -/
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
open Grothendieck Grothendieck.HornLifts
open Simplicial.Split.External
namespace Elements

abbrev total := nerve universal.{u}.total

def project : Hom total.{u} codes :=
  Native.read ((Reedy.present _).hom ≫ coherentNerve.map universal.projection ≫ (Reedy.present _).inv)

theorem presented : IsPullback (Reedy.present _).hom (Reedy.map project.{u})
    (coherentNerve.map universal.projection) (Reedy.present _).hom := by
  apply IsPullback.of_horiz_isIso
  constructor
  rw [project,Native.read_map,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem relative : Relative (Reedy.map project.{u}) :=
  (universal_relative (𝟙 _)).pull presented

variable {T : Double.{u+1}} (F : Hom T codes.{u})

def decode : Fam (live T) := ⟨⟨_,_,project,relative.reedy⟩,F⟩
abbrev projection := Sec.drop project F
abbrev value := (Sec.var project F).map

theorem reedy_square :
    IsPullback (Reedy.map (value F) ≫ (Reedy.present _).hom) (Reedy.map (projection F))
      (coherentNerve.map universal.projection) (Reedy.map F ≫ (Reedy.present _).hom) :=
  (Reedy.context project F).paste_horiz presented

theorem coherent : Relative (Reedy.map (projection F)) :=
  relative.pull (Reedy.context project F)

abbrev base := rowZero.obj (Reedy.obj T)
abbrev sum := rowZero.obj (Reedy.obj (decode F).total)
abbrev drop : sum F ⟶ base (T:=T) := rowZero.map (Reedy.map (projection F))
def code : base (T:=T) ⟶ catInfinity.{u} := rowZero.map (Reedy.map F) ≫ (row _).hom
def out : sum F ⟶ universal.{u}.total := rowZero.map (Reedy.map (value F)) ≫ (row _).hom

theorem square : IsPullback (out F) (drop F) universal.projection (code F) := by
  have h := (reedy_square F).map rowZero
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at h
  have e := h.paste_horiz (row_pullback universal.projection)
  rw [Category.assoc,Category.assoc] at e
  exact e

theorem cocartesian : IsCocartesianFibration (drop F) :=
  isCocartesianFibration_of_isPullback (square F) universal.cocartesian

def comparison : sum F ≅ (familyOf (code F)).total :=
  IsPullback.isoIsPullback _ _ (square F) (universal_square (code F))

theorem over : (comparison F).hom ≫ (familyOf (code F)).projection = drop F :=
  IsPullback.isoIsPullback_hom_snd _ _ (square F) (universal_square (code F))

theorem commutes : (comparison F).hom ≫ toUniversal (code F) = out F :=
  IsPullback.isoIsPullback_hom_fst _ _ (square F) (universal_square (code F))

theorem local_test (e : Δ[1] ⟶ sum F) :
    LocalEdge (drop F) e ↔ LocalEdge (familyOf (code F)).projection (e ≫ (comparison F).hom) := by
  rw [local_pullback universal.cocartesian (square F) e,universal_local (code F),Category.assoc,commutes]

end Elements
end
end RSTT.CategoryUniverse
