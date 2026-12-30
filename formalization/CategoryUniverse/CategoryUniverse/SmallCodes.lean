import CategoryUniverse.Sieve
import HigherToposTheory.Chapter3.SmallUniversalCartesianPullback
import SpaceBridge.Encode

/-! Codes of the universal family at the original fiber size. -/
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
open Grothendieck Grothendieck.HornLifts Simplicial.UniverseExtension
open Simplicial.Families.Universe SSet Simplicial.SpaceBridge
namespace SmallCodes
variable {K : SSet.{u+1}}

theorem small (b : K ⟶ catInfinity.{u}) (s : FunctorToTypes.Small.{u} K) :
    FunctorToTypes.Small.{u} (familyOf b).total := by
  have o : FunctorToTypes.Small.{u} K.op :=
    fun d => small_of_injective (f:=opObjEquiv) opObjEquiv.injective
  have h := small_ambientUniversalPullback (Diagram.code b) o
  intro d
  exact small_of_injective (f:=opObjEquiv) opObjEquiv.injective

theorem sections (b : K ⟶ catInfinity.{u}) (s : FunctorToTypes.Small.{u} K) :
    Small.{u} {f : K ⟶ universal.{u}.total // f ≫ universal.projection = b} := by
  let p := universal_square b
  let encode := fun f : {f : K ⟶ universal.total // f ≫ universal.projection = b} =>
    p.lift f.val (𝟙 K) (f.property.trans (Category.id_comp _).symm)
  have : Small.{u} (K ⟶ (familyOf b).total) := by
    have h := small b s
    apply small_of_injective (f:= fun f d (x : K.obj d) => f.app d x)
    intro f g e
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact congrFun (congrFun e d) x
  apply small_of_injective (f:=encode)
  intro f g e
  apply Subtype.ext
  simpa only [encode,IsPullback.lift_fst] using congrArg (· ≫ toUniversal b) e

theorem slots {m n : ℕ}
    (y : ((coherentNerve.obj catInfinity.{u}).obj (op ⦋m⦌)).obj (op ⦋n⦌)) :
    Small.{u} {x // ((coherentNerve.map universal.projection).app
      (op ⦋m⦌)).app (op ⦋n⦌) x = y} := by
  let b := coherentNerveSimplexEquiv _ _ _ y
  have h := sections b (by
    intro d
    have := smallOrdinal.{u} ⦋n⦌ d
    exact small_prod.{u} (α := (Δ[m] : SSet.{u+1}).obj d)
      (β := (ordinalGroupoidNerve.obj ⦋n⦌).obj d))
  apply small_of_injective (f := fun x => (⟨coherentNerveSimplexEquiv _ _ _ x.val,
    (coherentNerveSimplexEquiv_map universal.projection _ _ _).symm.trans
      (congrArg (coherentNerveSimplexEquiv _ _ _) x.property)⟩ : {f // f ≫ universal.projection = b}))
  intro x y e
  exact Subtype.ext ((coherentNerveSimplexEquiv _ _ _).injective (congrArg Subtype.val e))


def coding : Classification Elements.project.{u} Codes.d.{u} :=
  Codes.classify (presentSmall (p:=Elements.project) (fun y => slots y)) Elements.relative.reedy

abbrev forget := coding.{u}.name

def encode := (Categories.row catInfinity.{u}).inv ≫ rowZero.map (Reedy.map forget)
def tag := (Categories.row universal.{u}.total).inv ≫ rowZero.map (Reedy.map coding.tag)

theorem square : IsPullback tag.{u} universal.projection Sieve.display encode := by
  let _ : PreservesLimits rowZero.{u+1} :=
    verticallyDiscreteAdjRowZero.{u+1}.rightAdjoint_preservesLimits
  have h := (Simplicial.SpaceBridge.pull coding.{u}).map rowZero
  refine h.of_iso (Categories.row _) (Iso.refl _) (Categories.row _) (Iso.refl _)
    (by rw [tag,Iso.refl_hom,Category.comp_id,Iso.hom_inv_id_assoc])
    ?_ (by simp)
    (by rw [encode,Iso.refl_hom,Category.comp_id,Iso.hom_inv_id_assoc])
  unfold Categories.row Elements.project
  rw [External.Native.read_map, Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom,
    ← Category.assoc,← Functor.map_comp,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (rowZero.map (Reedy.present _).hom ≫ ·)
    (coherentNerveCompRowZeroIso.hom.naturality universal.projection)

theorem selected : ∃! j : catInfinity.{u} ⟶ Sieve.accepted, j ≫ Sieve.includeCode = encode :=
  (Sieve.factor _ square).mpr universal.cocartesian

def admitCode : catInfinity.{u} ⟶ Sieve.accepted := selected.exists.choose

theorem name : admitCode.{u} ≫ Sieve.includeCode = encode := selected.exists.choose_spec

theorem retract : AreHomotopic (admitCode.{u} ≫ Sieve.classifier) (𝟙 _) :=
  (Straightening.grothendieck_iff).mp (Sieve.classified _ square _ name) |>.symm


variable {T W : Double.{u+1}} (d : Hom T codes.{u})

def terms :
    Sec Elements.project d ≃ (Codes.el (forget.comp d)).Value :=
  ⟨coding.encode,coding.decode,coding.beta,coding.eta⟩

theorem term_pull (x : Sec Elements.project d) (r : Hom W T) :
    terms (d.comp r) (x.pull r) = (terms d x).pull r := coding.encode_pull x r

theorem computes :
    rowZero.map (Reedy.map (forget.comp d)) = Elements.code d ≫ encode := by
  rw [Elements.code,encode,Category.assoc,Iso.hom_inv_id_assoc]
  rfl

theorem factors :
    (Elements.code d ≫ admitCode) ≫ Sieve.includeCode =
      rowZero.map (Reedy.map (forget.comp d)) := by
  rw [Category.assoc,name,computes]

theorem recovers :
    AreHomotopic ((Elements.code d ≫ admitCode) ≫ Sieve.classifier) (Elements.code d) := by
  rw [Category.assoc]
  simpa only [Category.comp_id] using retract.comp_left (Elements.code d)

/-- Replace an accepted presentation by the small code of its classified family. -/
def normalize : Sieve.accepted.{u} ⟶ Sieve.accepted := Sieve.classifier ≫ admitCode

theorem unchanged : AreHomotopic (normalize.{u} ≫ Sieve.classifier) Sieve.classifier := by
  simpa only [normalize,Category.assoc,Category.comp_id] using
    retract.comp_left Sieve.classifier.{u}

theorem idempotent : AreHomotopic (normalize.{u} ≫ normalize) normalize := by
  simpa only [normalize,Category.assoc] using unchanged.{u}.comp_right admitCode

theorem same {X : SSet.{u+1}} (f g : X ⟶ Sieve.accepted.{u}) :
    AreHomotopic (f ≫ normalize) (g ≫ normalize) ↔
      Nonempty (Presents (pullback.snd Sieve.bundle f) (g ≫ Sieve.classifier)) := by
  let h := (Sieve.compares.baseChange (IsPullback.of_hasPullback _ f)).some
  rw [presentation_iff h.fib,← h.homotopic_iff]
  constructor
  · intro e
    have a := unchanged.comp_left f
    have b := unchanged.comp_left g
    have k := e.comp_right Sieve.classifier
    rw [Category.assoc,Category.assoc] at k
    exact a.symm.trans (k.trans b)
  · intro e
    simpa only [normalize,Category.assoc] using e.comp_right admitCode

end SmallCodes

namespace OrdinaryFamilies
open Simplicial.Split.External
variable {T : Double.{u+1}} (a : Hom T Codes.U.{u})

abbrev input := rowZero.map (Reedy.map a)
abbrev projection := rowZero.map (Reedy.map (Sec.drop Codes.d a))
abbrev total := rowZero.map (Reedy.map (Sec.var Codes.d a).map)

theorem square : IsPullback (total a) (projection a) Sieve.display (input a) :=
  (Reedy.context Codes.d a).map rowZero

theorem factor :
    (∃! c : Elements.base (T:=T) ⟶ Sieve.accepted, c ≫ Sieve.includeCode = input a) ↔
      IsCocartesianFibration (projection a) := Sieve.factor _ (square a)

open HomotopicalAlgebra TinyInterval.Derived

theorem tiny [InnerFibration (projection a)] :
    (∃! c : Elements.base (T:=T) ⟶ Sieve.accepted, c ≫ Sieve.includeCode = input a) ↔
    trivialFibrations _ (pullback.snd (TinyInterval.Derived.Selection.project (projection a))
      (TinyInterval.Derived.Selection.base (𝟙 _))) := by
  rw [factor,← TinyInterval.Derived.Selection.criterion]
  exact (Locus.classify _ (IsPullback.of_horiz_isIso
    (show CommSq (𝟙 _) (projection a) (projection a) (𝟙 _) from
      ⟨by rw [Category.id_comp,Category.comp_id]⟩))).symm

theorem refines (h : IsReedyFibrant (Reedy.obj T)) :
    IsCocartesianFibration (projection a) ↔
      ∃ d : Hom T codes.{u}, Nonempty (Straightening.Comparison (projection a) (Elements.code d)) := by
  constructor
  · intro ok
    obtain ⟨c,e,_⟩ := (factor a).mpr ok
    obtain ⟨g,w⟩ := extendRow h (Categories.complete catInfinity)
      (c ≫ Sieve.classifier ≫ (Categories.row _).inv)
    refine ⟨Native.read g,?_⟩
    rw [Elements.code,Native.read_map,w,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact Sieve.classified _ (square a) c e
  · rintro ⟨d,⟨k⟩⟩
    exact k.fib

theorem refines_tiny (h : IsReedyFibrant (Reedy.obj T)) [InnerFibration (projection a)] :
    trivialFibrations _ (pullback.snd (TinyInterval.Derived.Selection.project (projection a))
      (TinyInterval.Derived.Selection.base (𝟙 _))) ↔
      ∃ d : Hom T codes.{u}, Nonempty (Straightening.Comparison (projection a) (Elements.code d)) :=
  (tiny a).symm.trans ((factor a).trans (refines a h))

end OrdinaryFamilies
end
end RSTT.CategoryUniverse
