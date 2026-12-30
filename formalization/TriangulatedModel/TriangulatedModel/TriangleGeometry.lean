import TriangulatedModel.IntervalSyntax

/-!
# The comprehension of the triangle as a subobject of the square

Over any base the double sum has the universal property of ordered
pairs. Its inclusion in the square has a specified retraction.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable {X Y : Cubes.{u}}

def base (X : Cubes.{u}) : second X ⟶ X :=
  (I (first X)).projection ≫ (I X).projection

def point (f : Y ⟶ X) (i j : Y ⟶ interval) : Y ⟶ second X :=
  (I (first X)).pair
    ((I X).pair f ⟨i,terminalIsTerminal.hom_ext _ _⟩)
    ⟨j,terminalIsTerminal.hom_ext _ _⟩

@[reassoc] theorem point_base (f : Y ⟶ X) (i j : Y ⟶ interval) :
    point f i j ≫ base X = f := by
  rw [point,base,Family.pair_projection_assoc,Family.pair_projection]

@[reassoc] theorem point_left (f : Y ⟶ X) (i j : Y ⟶ interval) :
    point f i j ≫ left X = i := by
  rw [point,left,topVar,Family.pair_projection_assoc,Family.pair_coord]

@[reassoc] theorem point_right (f : Y ⟶ X) (i j : Y ⟶ interval) :
    point f i j ≫ right X = j := Family.pair_coord _ _ _

theorem square_ext {p q : Y ⟶ second X}
    (h : p ≫ base X = q ≫ base X) (l : p ≫ left X = q ≫ left X)
    (r : p ≫ right X = q ≫ right X) : p = q := by
  apply (I (first X)).square.hom_ext r
  apply (I X).square.hom_ext
  · rw [Category.assoc,Category.assoc]; exact l
  · rw [Category.assoc,Category.assoc]; exact h

def unpack (X : Cubes.{u}) : (triangle X).total ≅ (triangleCondition X).total :=
  ((I X).splitIso (slice X)).symm ≪≫
    ((I (first X)).splitIso (triangleCondition X)).symm

def forget (X : Cubes.{u}) : (triangle X).total ⟶ second X :=
  (unpack X).hom ≫ (triangleCondition X).projection

@[reassoc] theorem forget_base (X : Cubes.{u}) :
    forget X ≫ base X = (triangle X).projection := by
  apply (cancel_epi (unpack X).inv).mp
  rw [forget,← Category.assoc (unpack X).inv,Iso.inv_hom_id_assoc]
  change _ ≫ base X =
    ((I (first X)).packMap (triangleCondition X) ≫ (I X).packMap (slice X)) ≫
      ((I X).sigma (slice X)).projection
  rw [Category.assoc,Family.packMap_proj,← Category.assoc _ (slice X).projection,
    Family.packMap_proj,Category.assoc]
  rfl

instance forget_mono (X : Cubes.{u}) : Mono (forget X) := by
  have : Mono (triangleCondition X).d.p := id_mono
  have : Mono (triangleCondition X).projection := by
    change Mono (pullback.fst (triangleCondition X).name (triangleCondition X).d.p)
    infer_instance
  exact mono_comp _ _

theorem factors (p : Y ⟶ second X) :
    (∃ a : Y ⟶ (triangle X).total, a ≫ forget X = p) ↔
      Nonempty (Le (p ≫ right X) (p ≫ left X)).Value := by
  rw [le_pull]
  constructor
  · rintro ⟨a,rfl⟩
    let C := triangleCondition X
    exact ⟨⟨a ≫ (unpack X).hom ≫ C.coord,by
      change (_ ≫ _ ≫ _) ≫ C.d.p = (a ≫ (unpack X).hom ≫ C.projection) ≫ C.name
      rw [Category.assoc,Category.assoc,C.square.w,Category.assoc,Category.assoc]⟩⟩
  · rintro ⟨h⟩
    refine ⟨(triangleCondition X).pair p h ≫ (unpack X).inv,?_⟩
    rw [forget,Category.assoc,Iso.inv_hom_id_assoc,Family.pair_projection]

theorem ordered (p : Y ⟶ second X) :
    (∃ a : Y ⟶ (triangle X).total, a ≫ forget X = p) ↔ Below (p ≫ right X) (p ≫ left X) :=
  (factors p).trans (order _ _)

theorem meetJoin (i j : Y ⟶ interval) : meet (meet i j) (join i j) = meet i j := by
  rw [meetAssoc,joinComm,meetAbsorb]

def sortPoint (X : Cubes.{u}) := point (base X) (join (left X) (right X)) (meet (left X) (right X))

theorem descends (X : Cubes.{u}) :
    ∃ a : second X ⟶ (triangle X).total, a ≫ forget X = sortPoint X := by
  rw [factors,sortPoint,point_right,point_left]
  exact ⟨proof _ _ (meetJoin _ _)⟩

def sort (X : Cubes.{u}) := (descends X).choose

theorem sort_forget (X : Cubes.{u}) : sort X ≫ forget X = sortPoint X := (descends X).choose_spec

@[reassoc] theorem sort_base (X : Cubes.{u}) :
    sort X ≫ (triangle X).projection = base X := by
  rw [← forget_base,← Category.assoc,sort_forget,sortPoint,point_base]

theorem ordered_meet (X : Cubes.{u}) :
    meet (forget X ≫ right X) (forget X ≫ left X) = forget X ≫ right X :=
  equal _ _ ((factors (forget X)).mp ⟨𝟙 _,Category.id_comp _⟩).some

theorem sort_retract (X : Cubes.{u}) : forget X ≫ sort X = 𝟙 _ := by
  apply (cancel_mono (forget X)).mp
  rw [Category.assoc,sort_forget,Category.id_comp]
  apply square_ext
  · rw [Category.assoc,sortPoint,point_base]
  · rw [Category.assoc,sortPoint,point_left,join_pull]
    have e : meet (forget X ≫ left X) (forget X ≫ right X) = forget X ≫ right X :=
      (meetComm _ _).trans (ordered_meet X)
    exact (congrArg (join (forget X ≫ left X)) e.symm).trans (joinAbsorb _ _)
  · rw [Category.assoc,sortPoint,point_right,meet_pull,meetComm,ordered_meet]

end A2
end RSTT.Triangulated.Context
