import CategoryUniverse.Derived

/-! A second construction of the internal category. Use the category
of coherent families over the point, with preserving maps, as the code
object. Its construction does not reference the HTT category of categories.
The comparison to that presentation then identifies its universal family. -/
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
open Grothendieck Grothendieck.HornLifts Grothendieck.Straightening
namespace Intrinsic
abbrev point : SSet.{u} := Δ[0]
abbrev objects := Cocart point.{u}
abbrev carrier := Categories.nerve objects.{u}

theorem complete : IsCompleteSegalSpaceSpec (Reedy.obj carrier.{u}) :=
  @Categories.complete _ (cocart_quasicategory point)

def category : Fam empty.{u+1} := CodesModel.closed carrier complete.1.1

theorem rezk :
    Nonempty (interpretation complete.{u}.1.1 (Internal.rezkForm baseForm)).Value :=
  (rezk_iff _).mpr complete

/-- The diagram over a point has exactly one value. -/
def terminal : IsTerminal (Straightening.lift.obj point.{u}) :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => TypeCat.ofHom fun _ => ULift.up (SSet.stdSimplex.const 0 0 _) })
    fun _ _ => by
      ext n y
      exact ULift.down_injective (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

def pointIso : Straightening.lift.obj point.{u} ≅ 𝟙_ SSet.{u+1} :=
  terminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

def evaluate : FunCat point.{u} ≅ catInfinity.{u} :=
  Iso.trans
    { hom := (pre pointIso.inv).app catInfinity
      inv := (pre pointIso.hom).app catInfinity
      hom_inv_id := by
        rw [← NatTrans.comp_app,← pre_map,Iso.hom_inv_id,MonoidalClosed.pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app,← pre_map,Iso.inv_hom_id,MonoidalClosed.pre_id]; rfl }
    (MonoidalClosed.unitIsoSelf _)

def label : objects.{u} ⟶ catInfinity.{u} := straightenFunctor point ≫ evaluate.hom

theorem comparison : SimplicialMap.IsCategoricalEquivalence label.{u} :=
  (straighten_equivalence point).comp (.of_isIso _)

def classify : Hom carrier.{u} codes.{u} :=
  External.Native.read ((Reedy.present _).hom ≫ coherentNerve.map label ≫ (Reedy.present _).inv)

def family := Elements.decode classify.{u}

theorem read :
    Elements.code classify.{u} = (row objects).hom ≫ label := by
  unfold Elements.code classify
  rw [External.Native.read_map]
  unfold row
  rw [Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom,
    ← Category.assoc,← Functor.map_comp,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (rowZero.map (Reedy.present _).hom ≫ ·)
    (coherentNerveCompRowZeroIso.hom.naturality label)

theorem realizes : SimplicialMap.IsCategoricalEquivalence (Elements.code classify.{u}) := by
  rw [read]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp comparison

variable (B : SSet.{u})
def unstraighten : functorSimplicialSet (Straightening.lift.obj B) objects.{u} ⟶ Cocart B :=
  (ihom (Straightening.lift.obj B)).map label ≫ unstraightenFunctor B

theorem equivalence : SimplicialMap.IsCategoricalEquivalence (unstraighten B) := by
  have : objects.{u}.Quasicategory := cocart_quasicategory _
  exact (comparison.functorSimplicialSet_postcomp _).comp (unstraighten_equivalence B)



theorem represented (v : objects.{u} _⦋0⦌) :
    ∃ a : HornLifts.Family point.{u}, Nonempty
      (marked (HornLifts.vertex a.projection a.cocartesian) ≅ marked v) :=
  HornLifts.Family.represented v

def inverse : Straightening.Inverse label.{u} :=
  letI := cocart_quasicategory point.{u}
  Straightening.Inverse.choose comparison

def names :
    Hom (Diagrams.indexed B) carrier.{u} ≃ (Straightening.lift.obj B ⟶ objects.{u}) :=
  (Equiv.ofBijective Simplicial.SpaceBridge.Transport.row
    (show Function.Bijective (Simplicial.SpaceBridge.Transport.row
      (K:=Straightening.lift.obj B) (X:=carrier.{u})) from
      ⟨fun _ _ => Simplicial.SpaceBridge.Transport.faithful,
        Simplicial.SpaceBridge.Transport.liftRow⟩)).trans
          (Iso.homCongr (Iso.refl _) (row _))

theorem evaluate_name (d : Hom (Diagrams.indexed B) carrier.{u}) :
    Diagrams.index B (classify.comp d) = names B d ≫ label := by
  change 𝟙 _ ≫ Simplicial.SpaceBridge.Transport.row (classify.comp d) ≫ (row _).hom =
    (𝟙 _ ≫ Simplicial.SpaceBridge.Transport.row d ≫ (row _).hom) ≫ _
  rw [Category.id_comp,Category.id_comp,Category.assoc,← read]
  unfold Elements.code
  rw [← Category.assoc]
  rfl

theorem exists_name {Y : SSet.{u}} (q : Y ⟶ B) (h : IsCocartesianFibration q) :
    ∃ d : Hom (Diagrams.indexed B) carrier.{u}, Selection.codesFor q (classify.comp d) := by
  let F := Straightening.straighten q h
  refine ⟨(names B).symm (F ≫ inverse.map),?_⟩
  rw [Selection.codesFor,evaluate_name,Equiv.apply_symm_apply,Category.assoc]
  apply (Straightening.classifies q h).of_areHomotopic
  simpa only [Category.comp_id] using (inverse.counit.comp_left F).symm

open scoped TinyInterval.Derived

/-- Intrinsic codes classify exactly the pullbacks passing the relative tiny test. -/
theorem tiny {E X : SSet.{u}} (p : E ⟶ X) [SSet.InnerFibration p] (f : B ⟶ X) :
    HomotopicalAlgebra.trivialFibrations _ (pullback.snd
      (TinyInterval.Derived.Selection.project p) (TinyInterval.Derived.Selection.base f)) ↔
        ∃ d : Hom (Diagrams.indexed B) carrier.{u}, Selection.codesFor (pullback.snd p f)
          (classify.comp d) := by
  rw [Reflection.tiny]
  exact ⟨fun ⟨_,h⟩ => exists_name B _ h.1,fun ⟨d,h⟩ => ⟨classify.comp d,h⟩⟩

end Intrinsic
end
end RSTT.CategoryUniverse
