import HornLifts.Preserving.Saturation

/-! The image on maximal subgroupoids of arbitrary diagram categories. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open MonoidalClosed


variable {L : SSet.{u+1}}
theorem diagramOf_app {T : SSet.{u+1}} (f : T ⟶ unrestrictedCore B L) (t : T _⦋0⦌) :
    diagramOf B L (f.app _ t) =
      lift (𝟙 L) (SSet.const t) ≫ uncurry (f ≫ (equivalenceCore ((ihom L).obj (unrestricted B))).ι) := by
  rw [diagramOf,uncurry_natural_left,← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,whiskerLeft_fst,lift_fst,lift_fst]
  · rw [Category.assoc,whiskerLeft_snd,← Category.assoc,lift_snd,lift_snd,SSet.const_comp]

theorem selected_iff {T : SSet.{u+1}} [T.KanComplex] (f : T ⟶ unrestrictedCore B L) :
    (∃! g : T ⟶ preservingCore B L, g ≫ coreInclusion B L = f) ↔
      Subcomplex.range f ≤ selected B L := by
  let i := (equivalenceCore ((ihom L).obj (unrestricted B))).ι
  let j := (equivalenceCore ((ihom L).obj (preserving B))).ι
  have t := parameter_iff (uncurry (f ≫ i))
  have h : Subcomplex.range f ≤ selected B L ↔
      ∃! g : L ⊗ T ⟶ preserving B, g ≫ wide B = uncurry (f ≫ i) := by
    rw [t,selected,range_le_vertexSpannedSubcomplex_iff]
    apply forall_congr'
    intro a
    unfold Selected
    rw [diagramOf_app]
    exact (wide_iff _).symm
  rw [h]
  constructor
  · rintro ⟨g,rfl,_⟩
    have k : uncurry (g ≫ j) ≫ wide B = uncurry ((g ≫ coreInclusion B L) ≫ i) := by
      rw [← uncurry_natural_right,Category.assoc,Category.assoc]
      unfold i j
      rw [coreInclusion_ι]
    exact ⟨_,k,fun _ e => (cancel_mono _).mp (e.trans k.symm)⟩
  · rintro ⟨g,hg,_⟩
    obtain ⟨v,hv⟩ := (bijective_comp_equivalenceCore_ι _ T).2 (curry g)
    change v ≫ j = curry g at hv
    have w : v ≫ coreInclusion B L = f := by
      apply (cancel_mono i).mp
      rw [Category.assoc]
      have a : coreInclusion B L ≫ i = j ≫ (ihom L).map (wide B) := coreInclusion_ι _ _
      rw [a,← Category.assoc,hv,← curry_natural_right,hg,curry_uncurry]
    exact ⟨v,w,fun _ e => (cancel_mono _).mp (e.trans w.symm)⟩

theorem selected_range (B : SSet.{u}) (L : SSet.{u+1}) :
    Subcomplex.range (coreInclusion B L) = selected B L := by
  have := preserving_quasicategory B
  have : ((ihom L).obj (preserving B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (preservingCore B L).KanComplex := equivalenceCore_kanComplex _
  have t := (selected_iff (coreInclusion B L)).mp
    ⟨𝟙 _,Category.id_comp _,fun _ e => (cancel_mono _).mp (e.trans (Category.id_comp _).symm)⟩
  apply le_antisymm t
  obtain ⟨g,hg,_⟩ := (selected_iff (selected B L).ι).mpr (by
    rintro n _ ⟨x,rfl⟩
    exact x.2)
  intro n a ha
  let b : (selected B L).toSSet.obj n := ⟨a,ha⟩
  exact ⟨g.app n b, ConcreteCategory.congr_hom (NatTrans.congr_app hg n) b⟩

def selectedIso (B : SSet.{u}) (L : SSet.{u+1}) :
    preservingCore B L ≅ (selected B L).toSSet :=
  asIso (Subcomplex.toRange (coreInclusion B L)) ≪≫
    eqToIso (congrArg Subcomplex.toSSet (selected_range B L))

theorem selectedIso_ι (B : SSet.{u}) (L : SSet.{u+1}) :
    (selectedIso B L).hom ≫ (selected B L).ι = coreInclusion B L := by
  rw [selectedIso, Iso.trans_hom, Category.assoc]
  have t (p q : (unrestrictedCore B L).Subcomplex) (e : p = q) :
      (eqToIso (congrArg Subcomplex.toSSet e)).hom ≫ q.ι = p.ι := by
    subst q
    exact Category.id_comp _
  rw [t _ _ (selected_range B L)]
  exact Subcomplex.toRange_ι _

end RSTT.Grothendieck.HornLifts.Diagrams
