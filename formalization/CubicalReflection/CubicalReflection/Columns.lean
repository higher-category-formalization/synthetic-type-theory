import CubicalReflection.Right
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality

/-! The actual horizontal power of an extended coherent nerve.
Work columnwise, interchanging the horizontal and ordinal-groupoid
parameters, without a comparison of localization functors. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace TinyInterval.Derived.Columns
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 5000

variable {A B M N X Y : SSet.{u}} (K : SSet.{u})

def rotate (A B C : SSet.{u}) : A ⊗ B ⊗ C ⟶ B ⊗ A ⊗ C :=
  (α_ A B C).inv ≫ (β_ A B).hom ▷ C ≫ (α_ B A C).hom

theorem rotate_rotate : rotate A B X ≫ rotate B A X = 𝟙 _ := rfl

theorem rotate_right (g : X ⟶ Y) :
    (A ◁ (B ◁ g)) ≫ rotate A B Y = rotate A B X ≫ B ◁ (A ◁ g) := rfl

theorem rotate_left (i : A ⟶ B) :
    i ▷ (M ⊗ X) ≫ rotate B M X = rotate A M X ≫ M ◁ (i ▷ X) := rfl

def transpose :
    (K ⊗ X ⟶ (ihom M).obj A) ≃ (X ⟶ (ihom M).obj ((ihom K).obj A)) where
  toFun g := curry (curry (rotate K M X ≫ uncurry g))
  invFun g := curry (rotate M K X ≫ uncurry (uncurry g))
  left_inv g := by
    dsimp only
    rw [uncurry_curry,uncurry_curry,← Category.assoc,rotate_rotate,Category.id_comp,curry_uncurry]
  right_inv g := by
    dsimp only
    rw [uncurry_curry,← Category.assoc,rotate_rotate,Category.id_comp,curry_uncurry,curry_uncurry]

theorem trans_left (i : X ⟶ Y) (g : K ⊗ Y ⟶ (ihom M).obj A) :
    transpose K (K ◁ i ≫ g) = i ≫ transpose K g := by
  change curry (curry (rotate _ _ _ ≫ uncurry _)) = i ≫ curry (curry (rotate _ _ _ ≫ uncurry g))
  rw [uncurry_natural_left, ← curry_natural_left, ← curry_natural_left,
    ← Category.assoc, ← Category.assoc, rotate_right]

theorem trans_right (g : K ⊗ X ⟶ (ihom M).obj A) (f : A ⟶ B) :
    transpose K (g ≫ (ihom M).map f) =
      transpose K g ≫ (ihom M).map ((ihom K).map f) := by
  change curry (curry (rotate _ _ _ ≫ uncurry _)) = curry (curry _) ≫ _
  rw [uncurry_natural_right, ← curry_natural_right, ← curry_natural_right, Category.assoc]

theorem trans_middle (g : K ⊗ X ⟶ (ihom M).obj A) (i : N ⟶ M) :
    transpose K (g ≫ (pre i).app A) = transpose K g ≫ (pre i).app _ := by
  change curry (curry (rotate _ _ _ ≫ uncurry _)) = curry (curry _) ≫ _
  rw [uncurry_pre_app,curry_pre_app,← curry_natural_left,
    ← Category.assoc,← Category.assoc]
  rfl

abbrev columns (A : SSet.{u}) : Simplices.{u} :=
  ordinalGroupoidNerve.op ⋙ internalHom ⋙ (CategoryTheory.evaluation _ _).obj A

def iso (A : SSet.{u}) : (coherentNerve.obj A).flip ≅ columns A :=
  NatIso.ofComponents (fun n => (coherentNerveHorizontalColumnsIso.app n).app A) (by
    intro n m i
    exact NatTrans.congr_app (coherentNerveHorizontalColumnsIso.hom.naturality i) A)

variable {T : Simplices.{u}}

def interchange :
    ((T ⋙ tensorLeft K) ⟶ columns A) ≃ (T ⟶ columns ((ihom K).obj A)) where
  toFun g := {
    app n := transpose K (g.app n)
    naturality n m i := by
      rw [← trans_left, show K ◁ T.map i ≫ g.app m = g.app n ≫
        (pre (ordinalGroupoidNerve.map i.unop)).app A from g.naturality i, trans_middle]
      rfl }
  invFun g := {
    app n := (transpose K).symm (g.app n)
    naturality n m i := by
      apply (transpose K).injective
      change transpose K (K ◁ T.map i ≫ _) = transpose K (_ ≫
        (pre (ordinalGroupoidNerve.map i.unop)).app A)
      rw [trans_left, trans_middle, Equiv.apply_symm_apply]
      exact (congrArg (T.map i ≫ ·) ((transpose K).apply_symm_apply (g.app m))).trans (g.naturality i) }
  left_inv g := NatTrans.ext (funext fun _ => (transpose K).symm_apply_apply _)
  right_inv g := NatTrans.ext (funext fun _ => (transpose K).apply_symm_apply _)

variable {S : Simplices.{u}}

def flip {P Q : Simplices.{u}} : (P ⟶ Q) ≃ (P.flip ⟶ Q.flip) where
  toFun g := (CategoryTheory.flipFunctor _ _ _).map g
  invFun g := (CategoryTheory.flipFunctor _ _ _).map g
  left_inv _ := rfl
  right_inv _ := rfl

def toCols : (T ⟶ coherentNerve.obj A) ≃ (T.flip ⟶ columns A) :=
  flip.trans ((Iso.refl _).homCongr (iso A))

abbrev fm (i : T ⟶ S) := (CategoryTheory.flipFunctor _ _ _).map i

theorem cols_left (i : T ⟶ S) (f : S ⟶ coherentNerve.obj A) :
    toCols (i ≫ f) = fm i ≫ toCols f := by
  change 𝟙 _ ≫ fm (i ≫ f) ≫ (iso A).hom = fm i ≫ 𝟙 _ ≫ fm f ≫ (iso A).hom
  rw [Category.id_comp,Category.id_comp,← Category.assoc]
  rfl

def act (j : A ⟶ B) : columns A ⟶ columns B where
  app d := (ihom (ordinalGroupoidNerve.obj d.unop)).map j
  naturality _ _ i := (pre (ordinalGroupoidNerve.map i.unop)).naturality j

theorem cols_right (f : T ⟶ coherentNerve.obj A) (j : A ⟶ B) :
    toCols (f ≫ coherentNerve.map j) = toCols f ≫ act j := by
  change 𝟙 _ ≫ fm (f ≫ coherentNerve.map j) ≫ (iso B).hom =
    (𝟙 _ ≫ fm f ≫ (iso A).hom) ≫ act j
  have h : fm (coherentNerve.map j) ≫ (iso B).hom = (iso A).hom ≫ act j :=
    NatTrans.ext (funext fun d => (coherentNerveHorizontalColumnsIso.hom.app d).naturality j)
  rw [Category.id_comp,Category.id_comp,Category.assoc,← h,← Category.assoc]
  rfl

def cotensor :
    (verticallyDiscrete.obj K ⊗ T ⟶ coherentNerve.obj A) ≃
    (T ⟶ coherentNerve.obj ((ihom K).obj A)) :=
  toCols.trans ((interchange (T := T.flip) K).trans toCols.symm)

theorem cotensor_left (i : T ⟶ S)
    (f : verticallyDiscrete.obj K ⊗ S ⟶ coherentNerve.obj A) :
    cotensor K (verticallyDiscrete.obj K ◁ i ≫ f) = i ≫ cotensor K f := by
  apply toCols.injective
  rw [cols_left]
  simp only [cotensor,Equiv.trans_apply,Equiv.apply_symm_apply,cols_left]
  apply NatTrans.ext
  funext d
  exact trans_left K ((fm i).app d) ((toCols f).app d)

theorem cotensor_right (f : verticallyDiscrete.obj K ⊗ T ⟶ coherentNerve.obj A) (j : A ⟶ B) :
    cotensor K (f ≫ coherentNerve.map j) =
      cotensor K f ≫ coherentNerve.map ((ihom K).map j) := by
  apply toCols.injective
  rw [cols_right]
  simp only [cotensor,Equiv.trans_apply,Equiv.apply_symm_apply,cols_right]
  apply NatTrans.ext
  funext d
  exact trans_right (A := A) (M := ordinalGroupoidNerve.obj d.unop) (X := T.flip.obj d) K ((toCols f).app d) j
variable {P Q : Cubes.{u}}

def move (P : Cubes.{u}) : verticallyDiscrete.obj Δ[1] ⊗ restrict.obj P ≅ restrict.obj (P ⊗ interval) :=
  (β_ _ _) ≪≫ (commute 1).symm.app P

theorem move_natural (i : P ⟶ Q) :
    (move P).hom ≫ restrict.map (i ▷ interval) =
      verticallyDiscrete.obj Δ[1] ◁ restrict.map i ≫ (move Q).hom := rfl

abbrev param (P : Cubes.{u}) (A : SSet.{u}) :=
  (cylinder.homEquiv P (embed.obj (coherentNerve.obj A))).symm.trans
    ((inclusion.homEquiv (P ⊗ interval) (coherentNerve.obj A)).symm.trans
      (((move P).symm.homCongr (Iso.refl (coherentNerve.obj A))).trans
        ((cotensor Δ[1]).trans (inclusion.homEquiv _ _))))

theorem formula (g : P ⟶ power.obj (Locus.present.obj A)) :
    param P A g = inclusion.homEquiv _ _ (cotensor Δ[1]
      ((move P).hom ≫ (inclusion.homEquiv _ _).symm ((cylinder.homEquiv _ _).symm g))) := by
  simp only [param,Equiv.trans_apply,Iso.homCongr_apply,Iso.symm_inv,Iso.refl_hom,Category.comp_id]
  rfl

theorem param_left (i : P ⟶ Q) (g : Q ⟶ power.obj (Locus.present.obj A)) :
    param P A (i ≫ g) = i ≫ param Q A g := by
  rw [formula,formula,cylinder.homEquiv_naturality_left_symm,
    inclusion.homEquiv_naturality_left_symm, ← Category.assoc]
  change inclusion.homEquiv _ _
    (cotensor Δ[1] (((move P).hom ≫ restrict.map (i ▷ interval)) ≫ _)) = _
  rw [move_natural, Category.assoc,cotensor_left,inclusion.homEquiv_naturality_left]
  rfl

theorem param_right (g : P ⟶ power.obj (Locus.present.obj A)) (j : A ⟶ B) :
    param P B (g ≫ power.map (Locus.present.map j)) =
      param P A g ≫ Locus.present.map ((ihom Δ[1]).map j) := by
  rw [formula,formula,cylinder.homEquiv_naturality_right_symm]
  change inclusion.homEquiv _ _ (cotensor Δ[1]
    ((move P).hom ≫ (inclusion.homEquiv _ _).symm (_ ≫ embed.map (coherentNerve.map j)))) =
      _ ≫ embed.map (coherentNerve.map _)
  rw [inclusion.homEquiv_naturality_right_symm, ← Category.assoc,
    cotensor_right,inclusion.homEquiv_naturality_right]
  rfl

def powerIso (A : SSet.{u}) :
    power.obj (Locus.present.obj A) ≅ Locus.present.obj ((ihom Δ[1]).obj A) where
  hom := param _ _ (𝟙 _)
  inv := (param _ _).symm (𝟙 _)
  hom_inv_id := by
    apply (param _ A).injective
    rw [param_left,Equiv.apply_symm_apply,Category.comp_id]
  inv_hom_id := by rw [← param_left,Category.comp_id,Equiv.apply_symm_apply]

theorem power_natural (j : A ⟶ B) :
    power.map (Locus.present.map j) ≫ (powerIso B).hom =
      (powerIso A).hom ≫ Locus.present.map ((ihom Δ[1]).map j) := by
  change _ ≫ param _ B (𝟙 _) = param _ A (𝟙 _) ≫ _
  rw [← param_left, ← param_right,Category.id_comp,Category.comp_id]
end
end TinyInterval.Derived.Columns
