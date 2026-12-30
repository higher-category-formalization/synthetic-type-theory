import CategoryUniverse.Change
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization

/-! A comparison of the whole decoded display with the coherent nerve
of the classified family, including the actual marked output. -/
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
open Grothendieck Grothendieck.HornLifts Simplicial.Split.External
open HomotopicalAlgebra MorphismProperty
open scoped SSet.modelCategoryQuillen
namespace ReedyTotal

local instance model : ModelCategory SSet.{u} := kanQuillenModelCategory

abbrev weak := diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u}

theorem preserves {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (h : SSet.categoricalEquivalences f) : weak (coherentNerve.map f) := by
  obtain ⟨M,c⟩ := Reedy.compatible.{u}
  let _ := M
  rw [weak,← c.weak]
  obtain ⟨P,_,s,r,t,sr,st,hr,ht⟩ := h.exists_brownFactorization
  have lifts {X Y : SSet.{u}} {g : X ⟶ Y} (hg : (monomorphisms SSet).rlp g) :
      weakEquivalences _ (coherentNerve.map g) :=
    ((c.triv _).mpr (coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms hg)).2
  rw [← st,Functor.map_comp]
  refine (weakEquivalences _).comp_mem _ _ ?_ (lifts ht)
  apply (weakEquivalences _).of_postcomp _ _ (lifts hr)
  rw [← Functor.map_comp,sr,CategoryTheory.Functor.map_id]
  exact (weakEquivalences _).id_mem _

variable {B : SSet.{u+1}} (F : B ⟶ catInfinity.{u})

def name : Hom (nerve B) codes.{u} :=
  Native.read ((Reedy.present _).hom ≫ coherentNerve.map F ≫ (Reedy.present _).inv)

abbrev source := Reedy.obj (Elements.decode (name F)).total
abbrev drop := Reedy.map (Elements.projection (name F)) ≫ (Reedy.present _).hom
abbrev toElements := Reedy.map (Elements.value (name F)) ≫ (Reedy.present _).hom

theorem square : IsPullback (toElements F) (drop F)
    (coherentNerve.map universal.projection) (coherentNerve.map F) := by
  have h := Elements.reedy_square (name F)
  rw [name,Native.read_map,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id] at h
  exact h.paste_vert (IsPullback.of_vert_isIso
    (show CommSq ((Reedy.present _).hom ≫ coherentNerve.map F) (Reedy.present _).hom
      (𝟙 _) (coherentNerve.map F) from ⟨Category.comp_id _⟩))

def compare : source F ≅ coherentNerve.obj (familyOf F).total :=
  IsPullback.isoIsPullback _ _ (square F) (nerve_square F)

theorem over : (compare F).hom ≫ coherentNerve.map (familyOf F).projection = drop F :=
  IsPullback.isoIsPullback_hom_snd _ _ (square F) (nerve_square F)

theorem inverse_over :
    (compare F).inv ≫ drop F = coherentNerve.map (familyOf F).projection := by
  rw [← over,Iso.inv_hom_id_assoc]

variable {Y : SSet.{u+1}} {p : Y ⟶ B} (c : Straightening.Comparison p F)

def toGroth : MapOver p (familyOf F).projection := between c (Straightening.roundTrip F).some

def realize : coherentNerve.obj Y ⟶ source F :=
  coherentNerve.map (toGroth F c).hom ≫ (compare F).inv

theorem realize_over : realize F c ≫ drop F = coherentNerve.map p := by
  rw [realize,Category.assoc,inverse_over,← Functor.map_comp]
  exact congrArg (coherentNerve.map) (toGroth F c).over

theorem realize_weak [B.Quasicategory] : weak (realize F c) := by
  have : SSet.InnerFibration p := (criterion.mp c.fib).1
  have : SSet.InnerFibration (familyOf F).projection := (criterion.mp (familyOf F).cocartesian).1
  have := SSet.quasicategory_of_innerFibration p
  have : (familyOf F).total.Quasicategory := SSet.quasicategory_of_innerFibration (familyOf F).projection
  have h := preserves (f:=(toGroth F c).hom)
    (between_equivalence c (Straightening.roundTrip F).some).categoricalEquivalences
  obtain ⟨M,d⟩ := Reedy.compatible.{u+1}
  let _ := M
  rw [weak,← d.weak] at h ⊢
  exact (weakEquivalences _).comp_mem _ _ h ((weakEquivalences _).of_isIso _)

theorem output_comparison {X : SSet.{u}} [X.Quasicategory]
    (D : Straightening.lift.obj X ⟶ catInfinity.{u}) :
    ∃ g : coherentNerve.obj (Straightening.lift.obj (outputFamily D).total) ⟶ source D,
      g ≫ drop D = coherentNerve.map (Straightening.lift.map (output D)) ∧ weak g := by
  have : (Straightening.lift.obj X).Quasicategory := (quasicategory_ulift_iff X).mpr inferInstance
  let h := (compare_covariant (Straightening.result_classifies X D)).some
  exact ⟨realize D h, realize_over D h, realize_weak D h⟩


theorem complete [B.Quasicategory] : IsCompleteSegalSpaceSpec (source F) :=
  of_iso (compare F) (category_family (familyOf F).cocartesian).1

theorem closed [B.Quasicategory] : Fib (terminalMap (Elements.decode (name F)).total) :=
  (CodesModel.closed _ (complete F).1.1).d.ok

open Simplicial.Split.Parameter RSTT.FlatCriterion.Internal

def internal : Hom (nerve Y) (Elements.decode (name F)).total :=
  Native.read ((Reedy.present _).hom ≫ realize F c)

theorem transfers [B.Quasicategory] [Y.Quasicategory] :
    Nonempty (equivalent (carrier (terminalFib Y)) (carrier (closed F))
      (act _ _ (internal F c))).Value := by
  apply (equivalent_iff _ _ _).mpr
  have h := realize_weak F c
  obtain ⟨M,d⟩ := Reedy.compatible.{u+1}
  let _ := M
  rw [Levelwise,internal,Native.read_map,← d.weak]
  rw [weak,← d.weak] at h
  exact (weakEquivalences _).comp_mem _ _ ((weakEquivalences _).of_isIso _) h

open SSet
variable (a : Val category.{u})
abbrev point := SSet.yonedaEquiv.symm (global catInfinity a)
abbrev lifted := Straightening.lift.obj (named a).1
local instance smallQuasi : (named a).1.Quasicategory := (named a).2
local instance liftedQuasi : (lifted a).Quasicategory :=
  (quasicategory_ulift_iff _).mpr (smallQuasi a)

theorem read_point : ∃ f : (familyOf (point a)).total ⟶ lifted a, SSet.categoricalEquivalences f := by
  have h := (classification (Straightening.roundTrip (point a)).some).exists_lifted_fiber_equivalence
    (𝟙 _)
  rw [Category.id_comp, point, Equiv.apply_symm_apply] at h
  obtain ⟨g,hg⟩ := h
  let i := pullback.fst (familyOf (point a)).projection (𝟙 _)
  exact ⟨inv i ≫ g, SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hg⟩

theorem decodes :
    ∃ k : Hom (Elements.decode (name (point a))).total (nerve (lifted a)),
      Nonempty (equivalent (carrier (closed (point a))) (carrier (terminalFib (lifted a)))
        (act _ _ k)).Value := by
  obtain ⟨f,h⟩ := read_point a
  let q := familyOf (point a)
  have : InnerFibration q.projection := (criterion.mp q.cocartesian).1
  have : (familyOf (point a)).total.Quasicategory := quasicategory_of_innerFibration q.projection
  have w := preserves h
  refine ⟨Native.read ((compare (point a)).hom ≫ coherentNerve.map f ≫ (Reedy.present _).inv),
    (equivalent_iff _ _ _).mpr ?_⟩
  obtain ⟨M,d⟩ := Reedy.compatible.{u+1}
  let _ := M
  rw [Levelwise,Native.read_map,← d.weak]
  rw [weak,← d.weak] at w
  exact (weakEquivalences _).comp_mem _ _ ((weakEquivalences _).of_isIso _)
    ((weakEquivalences _).comp_mem _ _ w ((weakEquivalences _).of_isIso _))

end ReedyTotal
end
end RSTT.CategoryUniverse
