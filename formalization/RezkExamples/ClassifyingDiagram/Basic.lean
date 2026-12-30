import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The classifying diagram of an ordinary small category

The ambient coherent nerve uses ordinal groupoids as vertical weights.
For an ordinary category this is the double nerve defined by functors
from a product of an ordinal and a codiscrete groupoid.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable (C : Type u) [SmallCategory C]

abbrev diagram : BisimplicialSet.{u} := coherentNerve.obj (nerve C)

theorem complete : IsCompleteSegalSpaceSpec (diagram C) :=
  coherentNerve_completeSegal_conditions_of_quasicategory (nerve C)

def space : CompleteSegalSpace.{u} := ⟨diagram C, complete C⟩

abbrev Cell (m n : ℕ) := ((diagram C).obj (op ⦋m⦌)).obj (op ⦋n⦌)

abbrev Hor (m : ℕ) := ULift.{u} (Fin (m + 1))
abbrev Vert (n : ℕ) := Codiscrete (ULift.{u} (Fin (n + 1)))
abbrev Box (m n : ℕ) := Hor.{u} m × Vert.{u} n

abbrev Grid (m n : ℕ) := Box.{u} m n ⥤ C

def weight (m n : ℕ) : nerve (Box.{u} m n) ≅
    (Δ[m] : SSet.{u}) ⊗ ordinalGroupoidNerve.obj ⦋n⦌ where
  hom :=
    { app := fun d => ↾fun x =>
        ((SSet.stdSimplex.isoNerve.{u} m).inv.app d (x ⋙ CategoryTheory.Prod.fst _ _),
          x ⋙ CategoryTheory.Prod.snd _ _)
      naturality := by intros; rfl }
  inv :=
    { app := fun d => ↾fun x =>
        Functor.prod' ((SSet.stdSimplex.isoNerve.{u} m).hom.app d x.1) x.2
      naturality := by intros; rfl }
  hom_inv_id := by
    ext d x
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.stdSimplex.isoNerve.{u} m).hom_inv_id d) x.1

def nerveEquivalence (m n : ℕ) :
    Grid C m n ≃ (nerve (Box.{u} m n) ⟶ nerve C) :=
  (Cat.Hom.equivFunctor (Cat.of (Box.{u} m n)) (Cat.of C)).symm.trans
    nerveFunctor.fullyfaithful.homEquiv

def unweight (m n : ℕ) :
    ((Δ[m] : SSet.{u}) ⊗ ordinalGroupoidNerve.obj ⦋n⦌ ⟶ nerve C) ≃
      (nerve (Box.{u} m n) ⟶ nerve C) where
  toFun x := (weight m n).hom ≫ x
  invFun x := (weight m n).inv ≫ x
  left_inv x := (weight m n).inv_hom_id_assoc x
  right_inv x := (weight m n).hom_inv_id_assoc x

/-- Bidegree (m,n) of the complete Segal space is the set of grids. -/
def cells (m n : ℕ) : Cell C m n ≃ Grid C m n :=
  (coherentNerveSimplexEquiv (nerve C) ⦋m⦌ ⦋n⦌).trans
    ((unweight C m n).trans (nerveEquivalence C m n).symm)

variable {C} {m n j k : ℕ}

theorem nerve_cells (x : Cell C m n) :
    nerveMap (cells C m n x) =
      (weight m n).hom ≫ coherentNerveSimplexEquiv (nerve C) ⦋m⦌ ⦋n⦌ x :=
  (nerveEquivalence C m n).apply_symm_apply _

def horizontal (θ : ⦋j⦌ ⟶ ⦋m⦌) (n : ℕ) : Box.{u} j n ⥤ Box.{u} m n where
  obj p := (⟨θ.toOrderHom p.1.down⟩,p.2)
  map {x y} f := (homOfLE (θ.toOrderHom.monotone (leOfHom f.1 : x.1 ≤ y.1)),f.2)

def vertical (m : ℕ) (θ : ⦋k⦌ ⟶ ⦋n⦌) : Box.{u} m k ⥤ Box.{u} m n where
  obj p := (p.1,⟨⟨θ.toOrderHom p.2.as.down⟩⟩)
  map f := (f.1,f.2)

theorem horizontal_weight (θ : ⦋j⦌ ⟶ ⦋m⦌) (n : ℕ) :
    nerveMap (horizontal.{u} θ n) ≫ (weight m n).hom =
      (weight j n).hom ≫ (SSet.stdSimplex.map θ ▷ ordinalGroupoidNerve.obj ⦋n⦌) := by
  rfl

theorem vertical_weight (m : ℕ) (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    nerveMap (vertical.{u} m θ) ≫ (weight m n).hom =
      (weight m k).hom ≫ ((Δ[m] : SSet.{u}) ◁ ordinalGroupoidNerve.map θ) := by
  rfl

theorem cells_h (x : Cell C m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    cells C j n (((diagram C).map θ.op).app (op ⦋n⦌) x) =
      horizontal θ n ⋙ cells C m n x := by
  apply (nerveEquivalence C j n).injective
  change nerveMap (cells C j n (((diagram C).map θ.op).app (op ⦋n⦌) x)) =
    nerveMap (horizontal.{u} θ n) ≫ nerveMap (cells C m n x)
  rw [nerve_cells,nerve_cells,← Category.assoc,horizontal_weight,Category.assoc]
  exact congrArg (fun z => (weight.{u} j n).hom ≫ z)
    (coherentNerveSimplexEquiv_horizontal (nerve C) θ ⦋n⦌ x)

theorem cells_v (x : Cell C m n) (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    cells C m k (((diagram C).obj (op ⦋m⦌)).map θ.op x) =
      vertical m θ ⋙ cells C m n x := by
  apply (nerveEquivalence C m k).injective
  change nerveMap (cells C m k (((diagram C).obj (op ⦋m⦌)).map θ.op x)) =
    nerveMap (vertical.{u} m θ) ≫ nerveMap (cells C m n x)
  rw [nerve_cells,nerve_cells,← Category.assoc,vertical_weight,Category.assoc]
  exact congrArg (fun z => (weight.{u} m k).hom ≫ z)
    (coherentNerveSimplexEquiv_vertical (nerve C) ⦋m⦌ θ x)

end
end RSTT.ClassifyingDiagram
