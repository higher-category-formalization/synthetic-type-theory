import TriangulatedModel.Sections

/-!
# Cotensors in the vertical direction

Pointwise cotensors are right adjoint to tensoring by a constant
simplicial set. The comparison respects all changes of the weight.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open MonoidalCategory MonoidalClosed
variable {K L : SSet.{u}} {X Y : Cubes.{u}}

abbrev exp (K : SSet.{u}) := ihom (constant.obj K)
abbrev verticalPower (K : SSet.{u}) : Cubes.{u} ⥤ Cubes.{u} :=
  (Functor.whiskeringRight _ _ _).obj (ihom K)

def verticalPre (i : K ⟶ L) : verticalPower L ⟶ verticalPower K :=
  (Functor.whiskeringRight _ _ _).map (pre i)

def verticalAdj (K : SSet.{u}) : tensorLeft (constant.obj K) ⊣ verticalPower K :=
  Adjunction.whiskerRight Shapeᵒᵖ (ihom.adjunction K)

def powerIso (K : SSet.{u}) : exp K ≅ verticalPower K :=
  (ihom.adjunction _).rightAdjointUniq (verticalAdj K)

theorem vertical_curry (K : SSet.{u}) (g : constant.obj K ⊗ X ⟶ Y) (P : Shapeᵒᵖ) :
    ((verticalAdj K).homEquiv X Y g).app P =
      curry (g.app P : K ⊗ X.obj P ⟶ Y.obj P) := by
  rw [Adjunction.homEquiv_unit]
  rfl

theorem vertical_pre (i : K ⟶ L) (g : constant.obj L ⊗ X ⟶ Y) :
    (verticalAdj L).homEquiv X Y g ≫ (verticalPre i).app Y =
      (verticalAdj K).homEquiv X Y (constant.map i ▷ X ≫ g) := by
  ext P : 2
  rw [NatTrans.comp_app, vertical_curry, vertical_curry]
  exact curry_pre_app i (g.app P)

theorem powerIso_pre (i : K ⟶ L) (Y : Cubes.{u}) :
    (pre (constant.map i)).app Y ≫ (powerIso K).hom.app Y =
    (powerIso L).hom.app Y ≫ (verticalPre i).app Y := by
  let f := uncurry (𝟙 ((exp L).obj Y))
  have h : curry f = 𝟙 _ := curry_uncurry _
  have hc : curry f ≫ (powerIso L).hom.app Y = (verticalAdj L).homEquiv _ _ f :=
    compare_right (ihom.adjunction _) (verticalAdj _) _
  have hk : curry (constant.map i ▷ _ ≫ f) ≫ (powerIso K).hom.app Y =
      (verticalAdj K).homEquiv _ _ (constant.map i ▷ _ ≫ f) :=
    compare_right (ihom.adjunction _) (verticalAdj _) _
  rw [h, Category.id_comp] at hc
  rw [← curry_pre_app, h, Category.id_comp] at hk
  exact hk.trans ((vertical_pre i f).symm.trans (congrArg (· ≫ _) hc.symm))

/-- Preservation of vertical powers, natural both in the displayed space
and in the weight. -/
structure Cotensors (M : Cubes.{u} ⥤ Cubes.{u}) where
  iso (K : SSet.{u}) : exp K ⋙ M ≅ M ⋙ exp K
  comparison {K L : SSet.{u}} (i : K ⟶ L) (Y : Cubes.{u}) :
    M.map ((pre (constant.map i)).app Y) ≫ (iso K).hom.app Y =
    (iso L).hom.app Y ≫ (pre (constant.map i)).app (M.obj Y)

private theorem switch_square {A B C D : Cubes.{u}}
    {i : A ≅ C} {j : B ≅ D} {p : A ⟶ B} {q : C ⟶ D}
    (h : p ≫ j.hom = i.hom ≫ q) :
    q ≫ j.inv = i.inv ≫ p := by
  apply (cancel_mono j.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, h, Iso.inv_hom_id_assoc]

def Cotensors.pointwise (M : Cubes.{u} ⥤ Cubes.{u})
    (e : ∀ K : SSet.{u}, verticalPower K ⋙ M ≅ M ⋙ verticalPower K)
    (h : ∀ {K L : SSet.{u}} (i : K ⟶ L) (Y : Cubes.{u}),
      M.map ((verticalPre i).app Y) ≫ (e K).hom.app Y =
        (e L).hom.app Y ≫ (verticalPre i).app (M.obj Y)) : Cotensors M where
  iso K :=
    Functor.isoWhiskerRight (powerIso K) M ≪≫ e K ≪≫
    Functor.isoWhiskerLeft M (powerIso K).symm
  comparison := by
    intro K L i Y
    change M.map _ ≫ M.map ((powerIso K).hom.app Y) ≫ (e K).hom.app Y ≫ (powerIso K).inv.app (M.obj Y) =
      (M.map ((powerIso L).hom.app Y) ≫ (e L).hom.app Y ≫ (powerIso L).inv.app (M.obj Y)) ≫ _
    rw [← Category.assoc, ← M.map_comp, powerIso_pre, M.map_comp, Category.assoc, Category.assoc,
      Category.assoc, ← Category.assoc (M.map ((verticalPre i).app Y)), h, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact switch_square (i := (powerIso L).app (M.obj Y)) (j := (powerIso K).app (M.obj Y))
      (powerIso_pre i (M.obj Y))

def flatCotensors : Cotensors discrete.{u} := Cotensors.pointwise _ (fun _ => Iso.refl _) (by intros; rfl)
def opCotensors : Cotensors opposite.{u} := Cotensors.pointwise _ (fun _ => Iso.refl _) (by intros; rfl)
def idCotensors : Cotensors (𝟭 Cubes.{u}) := Cotensors.pointwise _ (fun _ => Iso.refl _) (by intros; rfl)


namespace SharpPower

abbrev A (K : SSet.{u}) :=
  discreteSharp.comp (ihom.adjunction (constant.obj K))
abbrev B (K : SSet.{u}) :=
  (ihom.adjunction (constant.obj K)).comp discreteSharp

def iso (K : SSet.{u}) : exp K ⋙ sharp ≅ sharp ⋙ exp K :=
  (A K).rightAdjointUniq (B K)

theorem preA (i : K ⟶ L) (g : constant.obj L ⊗ discrete.obj X ⟶ Y) :
    (A L).homEquiv X Y g ≫ sharp.map ((pre (constant.map i)).app Y) =
      (A K).homEquiv X Y (constant.map i ▷ discrete.obj X ≫ g) := by
  unfold A
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  change discreteSharp.homEquiv _ _ (curry g) ≫ sharp.map _ =
    discreteSharp.homEquiv _ _ (curry _)
  rw [← discreteSharp.homEquiv_naturality_right, curry_pre_app]

theorem preB (i : K ⟶ L) (g : discrete.obj (constant.obj L ⊗ X) ⟶ Y) :
    (B L).homEquiv X Y g ≫ (pre (constant.map i)).app (sharp.obj Y) =
      (B K).homEquiv X Y (discrete.map (constant.map i ▷ X) ≫ g) := by
  unfold B
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  change curry (discreteSharp.homEquiv _ _ g) ≫ _ =
    curry (discreteSharp.homEquiv _ _ (discrete.map _ ≫ g))
  rw [curry_pre_app, discreteSharp.homEquiv_naturality_left]

theorem comparison (i : K ⟶ L) (Y : Cubes.{u}) :
    sharp.map ((pre (constant.map i)).app Y) ≫ (iso K).hom.app Y =
    (iso L).hom.app Y ≫ (pre (constant.map i)).app (sharp.obj Y) := by
  let X := (exp L ⋙ sharp).obj Y
  let g := ((A L).homEquiv X Y).symm (𝟙 X)
  have h : (A L).homEquiv X Y g = 𝟙 X := Equiv.apply_symm_apply _ _
  have e := preA (X := X) i g
  have c := compare_right (A L) (B L) g
  rw [h, Category.id_comp] at e c
  rw [e]
  exact (compare_right (A K) (B K) (constant.map i ▷ discrete.obj X ≫ g)).trans
    ((preB (X := X) i g).symm.trans (congrArg (· ≫ _) c.symm))

end SharpPower

def sharpCotensors : Cotensors sharp.{u} :=
  ⟨SharpPower.iso, SharpPower.comparison⟩

end RSTT.Triangulated
