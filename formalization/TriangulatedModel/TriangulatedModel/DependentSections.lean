import TriangulatedModel.CylinderPath

/-!
# Dependent sections along a map

For a motive over X and a map i into X, the dependent product
of the pulled-back motive represents sections along i. We give
evaluation, its inverse, and restriction of ordinary sections.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}


namespace Section

variable (i : A ⟶ X) (M : Over X.left) {K L : Over B}

abbrev allSections := Products.result X.hom M.hom
abbrev atMap := Products.result A.hom (pullback.fst i.left M.hom)

def run (h : K ⟶ allSections M) : pullback K.hom X.hom ⟶ M.left :=
  (((Products.adj X.hom).homEquiv _ M).symm h).left

theorem run_over (h : K ⟶ allSections M) : run M h ≫ M.hom = second K X :=
  Over.w (((Products.adj X.hom).homEquiv _ M).symm h)

theorem run_ext {h k : K ⟶ allSections M} (e : run M h = run M k) : h = k :=
  ((Products.adj X.hom).homEquiv _ M).symm.injective (Over.OverMorphism.ext e)

theorem run_natural (t : K ⟶ L) (h : L ⟶ allSections M) :
    run M (t ≫ h) = changeBase t X ≫ run M h :=
  congrArg (fun z => Over.Hom.left z) ((Products.adj X.hom).homEquiv_naturality_left_symm t h)

def lift (f : pullback K.hom X.hom ⟶ M.left) (e : f ≫ M.hom = second K X) :
    K ⟶ allSections M := (Products.adj X.hom).homEquiv _ M (Over.homMk f e)

theorem run_lift (f : pullback K.hom X.hom ⟶ M.left) (e : f ≫ M.hom = second K X) :
    run M (lift M f e) = f :=
  congrArg (fun z => Over.Hom.left z)
    (((Products.adj X.hom).homEquiv _ M).symm_apply_apply (Over.homMk f e))

abbrev along := Over.mk (pullback.fst i.left M.hom)

def read (h : K ⟶ atMap i M) : pullback K.hom A.hom ⟶ M.left :=
  run (X := A) (along i M) h ≫ pullback.snd i.left M.hom

theorem read_over (h : K ⟶ atMap i M) : read i M h ≫ M.hom = second K A ≫ i.left := by
  have e : run (X := A) (along i M) h ≫ pullback.fst i.left M.hom = second K A :=
    run_over (X := A) (along i M) h
  rw [read,Category.assoc,← pullback.condition,← Category.assoc,e]

theorem read_ext {h k : K ⟶ atMap i M} (e : read i M h = read i M k) : h = k := by
  apply run_ext (X := A) (along i M)
  exact pullback.hom_ext ((run_over _ _).trans (run_over _ _).symm) e

theorem read_natural (t : K ⟶ L) (h : L ⟶ atMap i M) :
    read i M (t ≫ h) = changeBase t A ≫ read i M h := by
  rw [read,run_natural,Category.assoc,read]

def write (f : pullback K.hom A.hom ⟶ M.left) (e : f ≫ M.hom = second K A ≫ i.left) :
    K ⟶ atMap i M :=
  lift (X := A) (along i M) (pullback.lift _ _ e.symm) (pullback.lift_fst _ _ _)

theorem read_write (f : pullback K.hom A.hom ⟶ M.left) (e : f ≫ M.hom = second K A ≫ i.left) :
    read i M (write i M f e) = f := by
  rw [read,write,run_lift,pullback.lift_snd]

def restrict : allSections M ⟶ atMap i M :=
  write i M (((act i).app (allSections M)).left ≫ run M (𝟙 _)) (by
    rw [Category.assoc,run_over,act_second])

theorem read_restrict (h : K ⟶ allSections M) :
    read i M (h ≫ restrict i M) = ((act i).app K).left ≫ run M h := by
  have e : changeBase h A ≫ ((act i).app (allSections M)).left =
      ((act i).app K).left ≫ changeBase h X :=
    congrArg (fun z => Over.Hom.left z) ((act i).naturality h)
  have eq : changeBase h X ≫ run M (𝟙 _) = run M h := by
    rw [← run_natural,Category.comp_id]
  rw [read_natural,restrict,read_write,← Category.assoc,e,Category.assoc,eq]

end Section
end HomotopyPushout
end RSTT.Triangulated
