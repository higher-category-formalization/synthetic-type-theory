import TriangulatedModel.PhoaIso
import TriangulatedModel.TripleChange

/-! # Comparison with application of the function type of the interval -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace A2.Phoa
open MonoidalCategory CartesianMonoidalCategory Restriction

variable {X Y : Cubes.{u}}

abbrev fn (X : Cubes.{u}) := (I X).pi (I (first X))

def cylinder (X : Cubes.{u}) : X ⊗ interval ≅ first X where
  hom := (I X).pair (fst _ _) ⟨snd _ _,terminalIsTerminal.hom_ext _ _⟩
  inv := lift (I X).projection (topVar X)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,Family.pair_projection,Category.id_comp]
    · rw [Category.assoc,lift_snd,topVar,Family.pair_coord,Category.id_comp]
  inv_hom_id := by
    apply (I X).square.hom_ext
    · rw [Category.assoc,Family.pair_coord,Category.id_comp]
      exact lift_snd _ _
    · rw [Category.assoc,Family.pair_projection,lift_fst,Category.id_comp]

theorem graph_cylinder (i : X ⟶ interval) :
    lift (𝟙 X) i ≫ (cylinder X).hom = (I X).graph (value i) := by
  apply (I X).square.hom_ext
  · rw [Category.assoc,cylinder,Family.graph_coord]
    dsimp only
    rw [Family.pair_coord]
    exact lift_snd _ _
  · change (lift (𝟙 X) i ≫ (I X).pair _ _) ≫ _ = _
    rw [Category.assoc,Family.pair_projection,lift_fst,Family.graph_projection]

def arrows (X : Cubes.{u}) : (fn X).Value ≃ (X ⟶ maps) where
  toFun f := Power.curry ((cylinder X).hom ≫ ((I X).body (I _) f).val)
  invFun f := (I X).lam _ (value ((cylinder X).inv ≫ Power.uncurry f))
  left_inv f := by
    dsimp only
    rw [Power.uncurry_curry,Iso.inv_hom_id_assoc]
    exact (I X).eta _ _
  right_inv f := by
    dsimp only
    rw [Family.beta]
    dsimp only [value]
    rw [Iso.hom_inv_id_assoc,Power.curry_uncurry]

def atArg (f : (fn X).Value) (i : X ⟶ interval) : X ⟶ interval :=
  ((I X).app (I _) f (value i)).val

theorem app (f : (fn X).Value) (i : X ⟶ interval) :
    eval (arrows X f) i = atArg f i := by
  change lift (𝟙 X) i ≫ Power.uncurry (Power.curry ((cylinder X).hom ≫ _)) = _
  rw [Power.uncurry_curry,← Category.assoc,graph_cylinder]
  rfl

theorem fn_pull (p : Y ⟶ X) : fn Y = (fn X).pull p :=
  (step_along p).pi (axis_pull (step p))

def change (f : (fn X).Value) (p : Y ⟶ X) : (fn Y).Value :=
  ⟨p ≫ f.val,by
    change (p ≫ f.val) ≫ (fn X).d.p = _
    rw [Category.assoc,f.2]
    exact eq_of_heq (Family.mk.inj (fn_pull p)).2.symm⟩

theorem cylinder_step (p : Y ⟶ X) :
    (cylinder Y).hom ≫ step p = (p ▷ interval) ≫ (cylinder X).hom := by
  have b (X : Cubes.{u}) : (cylinder X).hom ≫ (I X).projection = fst _ _ :=
    Family.pair_projection _ _ _
  have t (X : Cubes.{u}) : (cylinder X).hom ≫ topVar X = snd _ _ :=
    Family.pair_coord _ _ _
  apply (I X).square.hom_ext
  · change _ ≫ topVar X = _ ≫ topVar X
    rw [Category.assoc,step_coord,t,Category.assoc,t]
    rfl
  · rw [Category.assoc,step_proj,← Category.assoc,b,Category.assoc,b]
    rfl

theorem arrows_pull (f : (fn X).Value) (p : Y ⟶ X) :
    arrows Y (change f p) = p ≫ arrows X f := by
  have h : Binder.Over f (change f p) p := rfl
  have ht := (step_along p).body (axis_pull (step p)) h
  have e : ((I Y).body (I _) (change f p)).val = step p ≫ ((I X).body (I _) f).val :=
    eq_of_heq (Element.mk.inj ht).2
  dsimp only [arrows, Equiv.coe_fn_mk]
  rw [e,← Category.assoc,cylinder_step,Category.assoc]
  have inj : Function.Injective (Power.uncurry (X := Y) (Y := interval)) :=
    Function.LeftInverse.injective (g := Power.curry) Power.curry_uncurry
  apply inj
  have pull (g : X ⟶ maps) : Power.uncurry (p ≫ g) = p ▷ interval ≫ Power.uncurry g := rfl
  rw [pull,Power.uncurry_curry,Power.uncurry_curry]

theorem app_pull (f : (fn X).Value) (p : Y ⟶ X) (i : X ⟶ interval) :
    atArg (change f p) (p ≫ i) = p ≫ atArg f i := by
  rw [← app,← app,arrows_pull,eval_pull]

theorem equation (f : (fn X).Value) (i : X ⟶ interval) :
    atArg f i = join (atArg f (lo X)) (meet (atArg f (hi X)) i) := by
  rw [← app,← app,← app,normal]

theorem ordered (f : (fn X).Value) :
    meet (atArg f (lo X)) (atArg f (hi X)) = atArg f (lo X) := by
  rw [← app,← app,at_top]

theorem determined {f g : (fn X).Value}
    (a : atArg f (lo X) = atArg g (lo X)) (b : atArg f (hi X) = atArg g (hi X)) : f = g :=
  (arrows X).injective (ext (by rw [app,app,a]) (by rw [app,app,b]))

end A2.Phoa
end RSTT.Triangulated.Context
