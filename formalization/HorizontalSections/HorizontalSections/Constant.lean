import HorizontalSections.Column

/-! Constant vertical parameters decode to constant ordinal groupoid families. -/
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
variable {D T E B : SSet.{u}} {n m : ℕ}

abbrev row (r : V.obj D ⟶ N.obj B) : D ⟶ B :=
  rowZero.map r ≫ coherentNerveCompRowZeroIso.hom.app B

set_option maxHeartbeats 120000 in
theorem zero (r : V.obj D ⟶ N.obj B) :
    realization 0 D B (fst _ _ ≫ r) = fst _ _ ≫ row r := by
  let y := rowZero.map r
  have h : (verticalSimplexAdjunction 0).homEquiv D (N.obj B) (fst (V.obj D) (verticalParameter Δ[0]) ≫ r) = y := by
    apply ((verticalSimplexAdjunction 0).homEquiv D (N.obj B)).symm.injective
    rw [Equiv.symm_apply_apply,Adjunction.homEquiv_symm_apply]
    apply NatTrans.ext; funext k; apply NatTrans.ext; funext l; apply ConcreteCategory.hom_ext; intro x
    change (r.app k).app l x.1 = (((verticalSimplexAdjunction 0).counit.app (N.obj B)).app k).app l
      (y.app _ x.1,x.2)
    rw [verticalSimplexAdjunction_counit_app_apply,SSet.yonedaEquiv_symm_app]
    exact ConcreteCategory.congr_hom (r.app k |>.naturality (SSet.stdSimplex.objEquiv x.2).op) x.1
  have c : (read 0 B).hom =
      coherentNerveCompRowZeroIso.hom.app B ≫ curry (snd (I 0) B) := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro x
    change ((coherentNerveHorizontalColumnIso 0).hom.app B).app _ x =
      (curry (snd (I 0) B)).app _ ((coherentNerveCompRowZeroIso.hom.app B).app _ x)
    rw [coherentNerveHorizontalColumnIso_hom_app_apply,coherentNerveCompRowZeroIso_hom_app_apply,
      ← SSet.yonedaEquiv_comp,← curry_natural_left]
    apply congrArg SSet.yonedaEquiv
    apply congrArg curry
    rw [whiskerLeft_snd,← Category.assoc]
    apply congrArg (· ≫ _)
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact ordinalGroupoidNerveZeroIsTerminal.hom_ext _ _
  rw [realize,col_apply,h,c,uncurry_natural_left,uncurry_natural_left,uncurry_curry,
    whiskerLeft_snd,whiskerLeft_snd_assoc]
  rfl

theorem constant (r : V.obj D ⟶ N.obj B) (n : ℕ) :
    realization n D B (fst _ _ ≫ r) = fst _ _ ≫ row r := by
  have h := vertical (D := D) (n := 0) (fst _ _ ≫ r) (SimplexCategory.isTerminalZero.from ⦋n⦌)
  rwa [whiskerLeft_fst_assoc,zero,whiskerLeft_fst_assoc] at h

end
end RSTT.HorizontalSections
