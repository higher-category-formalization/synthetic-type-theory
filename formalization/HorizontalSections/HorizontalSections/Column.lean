import CoherentYoneda.LiftFamily
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality

/-! A vertical standard simplex probes the coherent nerve by the ordinal
groupoid. Keep the test object D arbitrary, including the map from a point. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.HorizontalSections
open YonedaBridge
open ReedySliceRestriction
open CartesianMonoidalCategory MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
abbrev V := verticallyDiscrete.{u}
abbrev N := coherentNerve.{u}
abbrev I (n : ℕ) := ordinalGroupoidNerve.{u}.obj ⦋n⦌
abbrev col (n : ℕ) := horizontalColumnFunctor.{u} n
abbrev read (n : ℕ) (B : SSet.{u}) := (coherentNerveHorizontalColumnIso n).app B

variable {D T E B : SSet.{u}} {n m : ℕ}

def column (n : ℕ) (D E : SSet.{u}) :
    (V.obj D ⊗ verticalParameter Δ[n] ⟶ N.obj E) ≃ (D ⟶ (ihom (I n)).obj E) :=
  ((verticalSimplexAdjunction n).homEquiv D (N.obj E)).trans
    (Iso.homCongr (Iso.refl _) (read n E))

theorem col_apply (a : V.obj D ⊗ verticalParameter Δ[n] ⟶ N.obj E) :
    column n D E a = (verticalSimplexAdjunction n).homEquiv D (N.obj E) a ≫ (read n E).hom :=
  rfl

def realization (n : ℕ) (D E : SSet.{u}) :
    (V.obj D ⊗ verticalParameter Δ[n] ⟶ N.obj E) ≃ (D ⊗ I n ⟶ E) :=
  (column n D E).trans (((ihom.adjunction (I n)).homEquiv _ _).symm.trans
    (Iso.homCongr (β_ (I n) D) (Iso.refl E)))

theorem realize (a : V.obj D ⊗ verticalParameter Δ[n] ⟶ N.obj E) :
    realization n D E a = (β_ (I n) D).inv ≫ uncurry (column n D E a) :=
  by change _ ≫ _ ≫ 𝟙 E = _; rw [Category.comp_id]; rfl

theorem post (a : V.obj D ⊗ verticalParameter Δ[n] ⟶ N.obj E) (p : E ⟶ B) :
    realization n D B (a ≫ N.map p) = realization n D E a ≫ p := by
  have h : column n D B (a ≫ N.map p) = column n D E a ≫ (ihom (I n)).map p := by
    rw [col_apply,col_apply,Adjunction.homEquiv_naturality_right,Category.assoc,Category.assoc]
    exact congrArg (_ ≫ ·) ((coherentNerveHorizontalColumnIso n).hom.naturality p)
  rw [realize,h,uncurry_natural_right,realize,Category.assoc]

theorem pre (a : V.obj D ⊗ verticalParameter Δ[n] ⟶ N.obj E) (i : T ⟶ D) :
    realization n T E ((V.map i ▷ _) ≫ a) = (i ▷ I n) ≫ realization n D E a := by
  have h : column n T E ((V.map i ▷ _) ≫ a) = i ≫ column n D E a := by
    rw [col_apply,col_apply,← Category.assoc]
    exact congrArg (· ≫ _) ((verticalSimplexAdjunction n).homEquiv_naturality_left i a)
  rw [realize,h,uncurry_natural_left,realize,← Category.assoc,← Category.assoc,
    BraidedCategory.braiding_inv_naturality_left]

theorem vertical (a : V.obj D ⊗ verticalParameter Δ[n] ⟶ N.obj E) (i : ⦋m⦌ ⟶ ⦋n⦌) :
    realization m D E (V.obj D ◁ parameterMap (SSet.stdSimplex.map i) ≫ a) =
      D ◁ ordinalGroupoidNerve.map i ≫ realization n D E a := by
  let y := (verticalSimplexAdjunction n).homEquiv D (N.obj E) a
  let z := (horizontalColumnFunctors.map i.op).app (N.obj E)
  have h : (verticalSimplexAdjunction m).homEquiv D (N.obj E)
      (V.obj D ◁ parameterMap (SSet.stdSimplex.map i) ≫ a) = y ≫ z := by
    apply ((verticalSimplexAdjunction m).homEquiv D (N.obj E)).symm.injective
    rw [Equiv.symm_apply_apply]
    have t : a = (externalStandardSimplex n).map y ≫ (verticalSimplexAdjunction n).counit.app _ :=
      ((verticalSimplexAdjunction n).homEquiv D (N.obj E)).symm_apply_apply a |>.symm
    rw [t,Adjunction.homEquiv_symm_apply]
    ext k l x
    change (((verticalSimplexAdjunction n).counit.app (N.obj E)).app k).app l
      (y.app _ x.1,(SSet.stdSimplex.map i).app _ x.2) =
      (((verticalSimplexAdjunction m).counit.app (N.obj E)).app k).app l
        (((N.obj E).obj k).map i.op (y.app _ x.1),x.2)
    rw [verticalSimplexAdjunction_counit_app_apply,verticalSimplexAdjunction_counit_app_apply,
      SSet.yonedaEquiv_symm_app,SSet.yonedaEquiv_symm_app,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  have t : column m D E (V.obj D ◁ parameterMap (SSet.stdSimplex.map i) ≫ a) =
      column n D E a ≫ (MonoidalClosed.pre (ordinalGroupoidNerve.map i)).app E := by
    rw [col_apply,col_apply,h,Category.assoc,Category.assoc]
    exact congrArg (y ≫ ·) (NatTrans.congr_app (coherentNerveHorizontalColumnsIso.hom.naturality i.op) E)
  rw [realize,t,uncurry_pre_app,realize,← Category.assoc,← Category.assoc,
    BraidedCategory.braiding_inv_naturality_right]

end
end RSTT.HorizontalSections
