import TriangulatedModel.TriangleGeometry

/-!
# One step of the split descending simplex

The next coordinate is bounded above. The recursively computed
tail is stored before the proof of this bound in the nested sum.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context.A2.Clipped
open RSTT.Triangulated.Simplicial


variable {X Y : Cubes.{u}} (b : X ⟶ interval) (A : Family (first X))

abbrev comparison :=
  Le (A.projection ≫ topVar X) (A.projection ≫ (I X).projection ≫ b)

theorem comparison_pull :
    comparison b A = (Le (topVar X) ((I X).projection ≫ b)).pull A.projection :=
  le_pull _ _ _

abbrev layer := (I X).sigma (A.sigma (comparison b A))

def unpackLayer : (layer b A).total ≅ (comparison b A).total :=
  ((I X).splitIso _).symm ≪≫ (A.splitIso _).symm

def tail : (layer b A).total ⟶ A.total :=
  (unpackLayer b A).hom ≫ (comparison b A).projection

abbrev leading : (layer b A).total ⟶ interval :=
  tail b A ≫ A.projection ≫ topVar X

@[reassoc] theorem over :
    tail b A ≫ A.projection ≫ (I X).projection = (layer b A).projection := by
  apply (cancel_epi (unpackLayer b A).inv).mp
  rw [tail,Category.assoc (unpackLayer b A).hom,Iso.inv_hom_id_assoc]
  change _ =
    (A.packMap (comparison b A) ≫ (I X).packMap _) ≫
      ((I X).sigma (A.sigma (comparison b A))).projection
  rw [Category.assoc,Family.packMap_proj,← Category.assoc _ (A.sigma _).projection,
    Family.packMap_proj,Category.assoc]

instance : Mono (tail b A) := by
  have : Mono (comparison b A).d.p := id_mono
  have : Mono (comparison b A).projection := (comparison b A).square.mono_snd_of_mono
  exact mono_comp _ _

theorem admits (p : Y ⟶ A.total) :
    (∃ a : Y ⟶ (layer b A).total, a ≫ tail b A = p) ↔
      Below (p ≫ A.projection ≫ topVar X) (p ≫ A.projection ≫ (I X).projection ≫ b) := by
  rw [← order,le_pull]
  constructor
  · rintro ⟨a,rfl⟩
    let C := comparison b A
    exact ⟨⟨a ≫ (unpackLayer b A).hom ≫ C.coord,by
      change (_ ≫ _ ≫ _) ≫ C.d.p = (a ≫ (unpackLayer b A).hom ≫ C.projection) ≫ C.name
      rw [Category.assoc,Category.assoc,C.square.w,Category.assoc,Category.assoc]⟩⟩
  · rintro ⟨h⟩
    refine ⟨(comparison b A).pair p h ≫ (unpackLayer b A).inv,?_⟩
    rw [tail,Category.assoc,Iso.inv_hom_id_assoc,Family.pair_projection]

theorem leading_below : Below (leading b A) ((layer b A).projection ≫ b) := by
  rw [leading,← over_assoc]
  exact (admits b A (tail b A)).mp ⟨𝟙 _,Category.id_comp _⟩

theorem intervalPair {f g : Y ⟶ first X}
    (h : f ≫ topVar X = g ≫ topVar X)
    (e : f ≫ (I X).projection = g ≫ (I X).projection) : f = g :=
  (I X).square.hom_ext h e

def occupied (f : Y ⟶ X) (i : Y ⟶ interval) : Y ⟶ first X :=
  (I X).pair f ⟨i,terminalIsTerminal.hom_ext _ _⟩

@[reassoc] theorem occupied_base (f : Y ⟶ X) (i : Y ⟶ interval) :
    occupied f i ≫ (I X).projection = f := Family.pair_projection _ _ _

@[reassoc] theorem occupied_top (f : Y ⟶ X) (i : Y ⟶ interval) :
    occupied f i ≫ topVar X = i := Family.pair_coord _ _ _

end Context.A2.Clipped
end RSTT.Triangulated
