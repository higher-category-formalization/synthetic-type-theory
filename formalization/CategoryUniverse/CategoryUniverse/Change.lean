import CategoryUniverse.Transfer
import Straightening.BaseChange

/-! Reindex the actual display of elements and the exponential of diagrams. -/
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
open Simplicial.SpaceBridge
namespace Elements
variable {V W T : Double.{u+1}} (F : Hom T codes.{u}) (r : Hom W T)

abbrev along := rowZero.map (Reedy.map r)

def substitute : Hom (decode (F.comp r)).total (decode F).total :=
  Sec.extend (r.comp (projection (F.comp r))) (Sec.var project (F.comp r))

theorem substitute_id : substitute F (.id T) = .id _ := rfl

theorem substitute_comp (s : Hom V W) :
    substitute F (r.comp s) = (substitute F r).comp (substitute (F.comp r) s) := rfl

theorem change :
    IsPullback (Reedy.map (substitute F r)) (Reedy.map (projection (F.comp r)))
      (Reedy.map (projection F)) (Reedy.map r) := by
  apply IsPullback.of_right _ _ (Reedy.context project F)
  · exact Reedy.context project (F.comp r)
  · rfl

theorem code_change : code (F.comp r) = along r ≫ code F := by
  rw [code,code,← Category.assoc]
  rfl

def groth : (familyOf (code (F.comp r))).total ⟶ (familyOf (code F)).total :=
  (universal_square (code F)).lift (toUniversal (code (F.comp r)))
    ((familyOf (code (F.comp r))).projection ≫ along r)
    (by rw [Category.assoc,← code_change]; exact (universal_square _).w)

theorem groth_pullback :
    IsPullback (groth F r) (familyOf (code (F.comp r))).projection
      (familyOf (code F)).projection (along r) := by
  apply IsPullback.of_right _ _ (universal_square (code F))
  · rw [← code_change,groth,IsPullback.lift_fst]
    exact universal_square _
  · rw [groth,IsPullback.lift_snd]

theorem comparison_natural :
    along (substitute F r) ≫ (comparison F).hom =
      (comparison (F.comp r)).hom ≫ groth F r := by
  apply (universal_square (code F)).hom_ext
  · rw [Category.assoc,Category.assoc,commutes,groth,IsPullback.lift_fst,commutes]
    change _ ≫ (_ ≫ _) = _ ≫ _
    rw [← Category.assoc]
    rfl
  · rw [Category.assoc,Category.assoc,over,groth,IsPullback.lift_snd,← Category.assoc,over]
    rfl

end Elements

namespace Diagrams
open Transport (context)
variable {A B : SSet.{u+1}} (r : A ⟶ B)

def onContext : Hom (context A) (context B) :=
  ⟨fun {m _} x => r.app (op ⦋m⦌) x,fun p _ x =>
      ConcreteCategory.congr_hom (r.naturality (write p).op) x⟩

abbrev precompose := Double.restrict (onContext r) codes.{u}
abbrev change : source B ⟶ source A := Elements.along (precompose r)

theorem comparison_natural :
    change r ≫ (comparison A).hom = (comparison B).hom ≫ (pre r).app catInfinity := by
  obtain ⟨s,h⟩ := Transport.liftRow (X:=diagrams B) (𝟙 (source B))
  have e : (comparison B).hom = MonoidalClosed.curry (Elements.names _ (ev B s)) := by
    rw [← evaluates,MonoidalClosed.curry_uncurry,h,Category.id_comp]
  rw [e,MonoidalClosed.curry_pre_app,← Category.id_comp (change r),← h]
  change Transport.row ((precompose r).comp s) ≫ _ = _
  apply MonoidalClosed.uncurry_injective
  rw [evaluates,MonoidalClosed.uncurry_curry]
  rfl

open Straightening
theorem transfer_natural {X Y : SSet.{u}} (j : X ⟶ Y) :
    AreHomotopic (transfer Y ≫ reindex j)
      (change (Straightening.lift.map j) ≫ transfer X) := by
  rw [transfer,transfer,Category.assoc,← Category.assoc (change _),comparison_natural,Category.assoc]
  exact (reindex_unstraighten j).comp_left _

end Diagrams
end
end RSTT.CategoryUniverse
