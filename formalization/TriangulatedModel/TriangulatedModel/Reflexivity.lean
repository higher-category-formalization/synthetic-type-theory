import TriangulatedModel.PathFibration

/-!
# Constant vertical families and modal powers

The cotensor comparisons preserve the constant family, which supplies
reflexivity and the boundary of a path in a fixed fiber.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

variable {M : Cubes.{u} ⥤ Cubes.{u}} {K L : SSet.{u}} {X Y : Cubes.{u}}

def still (K : SSet.{u}) (X : Cubes.{u}) : X ⟶ (exp K).obj X :=
  curry (snd (constant.obj K) X)

def Normal (C : Cotensors M) : Prop :=
  ∀ (K : SSet.{u}) (X : Cubes.{u}),
    M.map (still K X) ≫ (C.iso K).hom.app X = still K (M.obj X)

def fixed (K : SSet.{u}) (X : Cubes.{u}) : X ⟶ (verticalPower K).obj X :=
  (verticalAdj K).homEquiv X X (snd _ _)

theorem still_power (K : SSet.{u}) (X : Cubes.{u}) :
    still K X ≫ (powerIso K).hom.app X = fixed K X :=
  compare_right (ihom.adjunction _) (verticalAdj _) _

theorem still_pre (i : K ⟶ L) (X : Cubes.{u}) :
    still L X ≫ (pre (constant.map i)).app X = still K X := by
  unfold still
  rw [curry_pre_app, whiskerRight_snd]

theorem still_natural (K : SSet.{u}) (f : X ⟶ Y) :
    still K X ≫ (exp K).map f = f ≫ still K Y := by
  unfold still exp
  rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

theorem pointwise_normal (e : ∀ K : SSet.{u}, verticalPower K ⋙ M ≅ M ⋙ verticalPower K)
    (h : ∀ {K L : SSet.{u}} (i : K ⟶ L) (Y : Cubes.{u}),
      M.map ((verticalPre i).app Y) ≫ (e K).hom.app Y =
        (e L).hom.app Y ≫ (verticalPre i).app (M.obj Y))
    (g : ∀ (K : SSet.{u}) (X : Cubes.{u}),
      M.map (fixed K X) ≫ (e K).hom.app X = fixed K (M.obj X)) :
    Normal (Cotensors.pointwise M e h) := by
  intro K X
  change M.map _ ≫ M.map ((powerIso K).hom.app X) ≫ (e K).hom.app X ≫
    (powerIso K).inv.app (M.obj X) = _
  rw [← Category.assoc, ← M.map_comp, still_power, ← Category.assoc, g]
  exact ((still_power K (M.obj X)).symm ▸
    (show still K (M.obj X) ≫ (powerIso K).hom.app (M.obj X) ≫ (powerIso K).inv.app (M.obj X) =
      still K (M.obj X) by rw [Iso.hom_inv_id_app]; exact Category.comp_id _))

theorem flat_normal : Normal flatCotensors.{u} :=
  pointwise_normal (M := discrete) (fun _ => Iso.refl _) (by intros; rfl) (by intros; rfl)

theorem op_normal : Normal opCotensors.{u} :=
  pointwise_normal (M := opposite) (fun _ => Iso.refl _) (by intros; rfl) (by intros; rfl)

theorem id_normal : Normal idCotensors.{u} :=
  pointwise_normal (M := 𝟭 _) (fun _ => Iso.refl _) (by intros; rfl) (by intros; rfl)

theorem sharp_normal : Normal sharpCotensors.{u} := by
  intro K X
  let Y := sharp.obj X
  let e : discrete.obj Y ⟶ X := discreteSharp.counit.app X
  let f := snd (constant.obj K) (discrete.obj Y) ≫ e
  have h : discreteSharp.homEquiv Y X e = 𝟙 Y := by
    rw [Adjunction.homEquiv_unit]
    exact discreteSharp.right_triangle_components X
  have a : (SharpPower.A K).homEquiv Y X f = sharp.map (still K X) := by
    unfold SharpPower.A
    rw [Adjunction.comp_homEquiv]
    change discreteSharp.homEquiv _ _ (curry (snd _ _ ≫ e)) = _
    rw [curry_natural_right]
    change discreteSharp.homEquiv Y _ (still K (discrete.obj Y) ≫ (exp K).map e) = _
    rw [still_natural, discreteSharp.homEquiv_naturality_right, h, Category.id_comp]
  have b : (SharpPower.B K).homEquiv Y X f = still K Y := by
    unfold SharpPower.B
    rw [Adjunction.comp_homEquiv]
    change curry (discreteSharp.homEquiv _ _ (discrete.map (snd (constant.obj K) Y) ≫ e)) = _
    rw [discreteSharp.homEquiv_naturality_left, h, Category.comp_id]
    rfl
  rw [← a]
  exact (compare_right (SharpPower.A K) (SharpPower.B K) f).trans b

end RSTT.Triangulated
