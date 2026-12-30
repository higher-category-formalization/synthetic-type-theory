import GroupoidAxes.Comparison
import Mathlib.CategoryTheory.HomCongr
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero

/-!
# A strict diagonal restriction for the coherent nerve

An n-simplex on the diagonal is a map Δ[n] × I[n] → A, where I[n] is
the nerve of the indiscrete groupoid on n+1 objects. Restrict along
the graph of the functor [n] → I[n]. Its composite with the zero-row
inclusion is an isomorphism for every A.
-/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open RSTT.RezkComparison RSTT.Simplicial.Transfer.Reedy RSTT.YonedaBridge
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.RezkComparison.GroupoidAxes
noncomputable section
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
variable {X Y : BisimplicialSet.{u}}

namespace Coherent
open CartesianMonoidalCategory (fst snd lift)
variable {A B : SSet.{u}}

abbrev D := coherentNerve.{u} ⋙ bisimplicialDiagonal
abbrev R := coherentNerve.{u} ⋙ rowZero

def includeOrder (n : SimplexCategory) :
    ULift.{u} (Fin (n.len + 1)) ⥤ Codiscrete (ULift.{u} (Fin (n.len + 1))) where
  obj i := ⟨i⟩
  map _ := ()

def weight (n : SimplexCategory) :
    SSet.stdSimplex.{u}.obj n ⟶ ordinalGroupoidNerve.obj n where
  app d := ↾fun x => (SSet.stdSimplex.isoNerve.{u} n.len).hom.app d x ⋙ includeOrder.{u} n
  naturality _ _ _ := by rfl

theorem weight_natural {m n : SimplexCategory} (θ : m ⟶ n) :
    weight.{u} m ≫ ordinalGroupoidNerve.map θ = SSet.stdSimplex.map θ ≫ weight n := by
  rfl

def graph (n : SimplexCategory) : SSet.stdSimplex.{u}.obj n ⟶
    SSet.stdSimplex.obj n ⊗ ordinalGroupoidNerve.obj n :=
  lift (𝟙 _) (weight n)

theorem graph_natural {m n : SimplexCategory} (θ : m ⟶ n) :
    graph.{u} m ≫ (SSet.stdSimplex.obj m ◁ ordinalGroupoidNerve.map θ) ≫
      (SSet.stdSimplex.map θ ▷ ordinalGroupoidNerve.obj n) =
      SSet.stdSimplex.map θ ≫ graph n := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [graph,weight_natural]

private theorem restrict_natural (A : SSet.{u}) {m n : SimplexCategory}
    (θ : m ⟶ n) (z : ((coherentNerve.obj A).obj (op n)).obj (op n)) :
    SSet.yonedaEquiv (graph m ≫ coherentNerveSimplexEquiv A m m
      (((coherentNerve.obj A).obj (op m)).map θ.op
        (((coherentNerve.obj A).map θ.op).app (op n) z))) =
      A.map θ.op (SSet.yonedaEquiv (graph n ≫ coherentNerveSimplexEquiv A n n z)) := by
  rw [coherentNerveSimplexEquiv_vertical,coherentNerveSimplexEquiv_horizontal,
    SSet.yonedaEquiv_naturality,← Category.assoc,← Category.assoc,
    Category.assoc (graph _),graph_natural,Category.assoc]

def project (A : SSet.{u}) : D.obj A ⟶ A where
  app d := ↾fun z => SSet.yonedaEquiv
    (graph d.unop ≫ coherentNerveSimplexEquiv A d.unop d.unop z)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro z
    exact restrict_natural A θ.unop z

def projection : D.{u} ⟶ 𝟭 SSet where
  app := project
  naturality A B f := by
    ext d z
    change SSet.yonedaEquiv (graph d.unop ≫ coherentNerveSimplexEquiv B d.unop d.unop
      (((coherentNerve.map f).app d).app d z)) =
      f.app d (SSet.yonedaEquiv (graph d.unop ≫ coherentNerveSimplexEquiv A d.unop d.unop z))
    rw [coherentNerveSimplexEquiv_map,← Category.assoc,SSet.yonedaEquiv_comp]

def graphZero (n : SimplexCategory) :
    SSet.stdSimplex.{u}.obj n ≅ SSet.stdSimplex.obj n ⊗ ordinalGroupoidNerve.obj ⦋0⦌ where
  hom := graph n ≫ (SSet.stdSimplex.obj n ◁ ordinalGroupoidNerve.map (SimplexCategory.isTerminalZero.from n))
  inv := fst _ _
  hom_inv_id := by simp [graph]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [graph]
    · exact ordinalGroupoidNerveZeroIsTerminal.hom_ext _ _

def rowAt (A : SSet.{u}) (d : SimplexCategoryᵒᵖ) : (R.obj A).obj d ≃ A.obj d :=
  (coherentNerveSimplexEquiv A d.unop ⦋0⦌).trans
    (((graphZero d.unop).symm.homCongr (Iso.refl A)).trans SSet.yonedaEquiv)

theorem rowAt_eval (A : SSet.{u}) (d : SimplexCategoryᵒᵖ) (z : (R.obj A).obj d) :
    rowAt A d z = (Axes.horizontal (coherentNerve.obj A) ≫ project A).app d z := by
  change SSet.yonedaEquiv ((graphZero d.unop).hom ≫
    coherentNerveSimplexEquiv A d.unop ⦋0⦌ z ≫ 𝟙 _) =
      SSet.yonedaEquiv (graph d.unop ≫ coherentNerveSimplexEquiv A d.unop d.unop
        (((coherentNerve.obj A).obj d).map (SimplexCategory.isTerminalZero.from d.unop).op z))
  rw [Category.comp_id,coherentNerveSimplexEquiv_vertical,← Category.assoc]
  rfl

theorem row_isIso (A : SSet.{u}) : IsIso (Axes.horizontal (coherentNerve.obj A) ≫ project A) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro d
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h : ⇑(ConcreteCategory.hom ((Axes.horizontal (coherentNerve.obj A) ≫ project A).app d)) =
      ⇑(rowAt A d) := funext fun z => (rowAt_eval A d z).symm
  rw [h]
  exact (rowAt A d).bijective

def row (A : SSet.{u}) : R.obj A ≅ A :=
  let : IsIso (Axes.horizontal (coherentNerve.obj A) ≫ project A) := row_isIso A
  asIso (Axes.horizontal (coherentNerve.obj A) ≫ project A)

theorem row_project (A : SSet.{u}) :
    Axes.horizontal (coherentNerve.obj A) ≫ project A = (row A).hom := rfl

def embed (A : SSet.{u}) : A ⟶ D.obj A :=
  (row A).inv ≫ Axes.horizontal (coherentNerve.obj A)

@[reassoc] theorem retract (A : SSet.{u}) : embed A ≫ project A = 𝟙 A := by
  rw [embed,Category.assoc,row_project,Iso.inv_hom_id]

theorem embed_natural (f : A ⟶ B) : embed A ≫ D.map f = f ≫ embed B := by
  have hr : R.map f ≫ (row B).hom = (row A).hom ≫ f := by
    rw [← row_project,← row_project]
    change rowZero.map (coherentNerve.map f) ≫ _ = _ ≫ _
    rw [← Category.assoc,← Axes.horizontal_natural,Category.assoc]
    exact congrArg (Axes.horizontal _ ≫ ·) (projection.naturality f)
      |>.trans (Category.assoc _ _ _).symm
  have he : (row A).inv ≫ R.map f = f ≫ (row B).inv := by
    apply (cancel_mono (row B).hom).mp
    rw [Category.assoc,hr,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  unfold embed
  rw [Category.assoc]
  change _ ≫ Axes.horizontal _ ≫ bisimplicialDiagonal.map (coherentNerve.map f) = _
  rw [Axes.horizontal_natural,← Category.assoc]
  exact (congrArg (· ≫ Axes.horizontal _) he).trans (Category.assoc _ _ _)

theorem embed_weak (A : SSet.{u}) [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (embed A) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (Axes.horizontal_weak (coherentNerve_completeSegal_conditions_of_quasicategory A).1.1)

theorem project_weak (A : SSet.{u}) [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (project A) :=
  (square (show embed A ≫ project A = 𝟙 A ≫ 𝟙 A by rw [retract,Category.id_comp])
    (embed_weak A) (simplicialGeometricWeakEquivalences.id_mem _)).mp
      (simplicialGeometricWeakEquivalences.id_mem _)

/-- A genuine Kan complex gives a groupoidal CSS, including higher spaces. -/
theorem groupoidal (A : SSet.{u}) [A.KanComplex] : GroupoidalCSS (coherentNerve.obj A) := by
  let : A.Quasicategory := inferInstance
  have c := coherentNerve_completeSegal_conditions_of_quasicategory A
  have k : (rowZero.obj (coherentNerve.obj A)).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (row A).hom
  exact (Groupoidal.theorem1010 c.1.1).mp (Groupoidal.discrete c k)

theorem object_projection (A : SSet.{u}) [A.KanComplex] :
    simplicialGeometricWeakEquivalences (Axes.vertical (coherentNerve.obj A) ≫ project A) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (vertical (groupoidal A)) (project_weak A)

end Coherent
end
end RSTT.RezkComparison.GroupoidAxes
