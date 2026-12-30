import TriangulatedModel.FlatPathTerm

/-! # Naturality of the function interpreting the flat path comparison -/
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



open RSTT.LICS
namespace Context.Locked
open ModeAction Modal.Paths

variable {Γ Δ : Cubes.{u+1}} (A : Family ((lock .flat).obj Γ))
    (h : A.d.Bounded) (a b : A.Value)

theorem lam_of_variables {Δ : Cubes.{u}} (D C : Display.{u}) (x y : Δ ⟶ D.V)
    (m : (Family.mk D x).total ⟶ C.V) (n : (Family.mk D y).total ⟶ C.V)
    (s : (Family.mk C m).Value) (t : (Family.mk C n).Value) (e : x = y)
    (h : ∀ (P : Cubes.{u}) (f : P ⟶ (Family.mk D x).total) (g : P ⟶ (Family.mk D y).total),
      f ≫ (Family.mk D x).projection = g ≫ (Family.mk D y).projection →
      f ≫ (Family.mk D x).coord = g ≫ (Family.mk D y).coord → f ≫ s.val = g ≫ t.val) :
    ((Family.mk D x).lam (Family.mk C m) s).val =
      ((Family.mk D y).lam (Family.mk C n) t).val := by
  subst y
  have b := h _ (𝟙 _) (𝟙 _) rfl rfl
  rw [Category.id_comp,Category.id_comp] at b
  have a : m = n := s.2.symm.trans ((congrArg (· ≫ C.p) b).trans t.2)
  subst n
  rw [show s = t from Subtype.ext b]

variable (k : Δ ⟶ Γ)

theorem flatSource_name :
    (flatSource (subst .flat A k) h (substitute a ((lock .flat).map k))
      (substitute b ((lock .flat).map k))).name = k ≫ (flatSource A h a b).name := by
  unfold flatSource
  rw [← pathName_endpoints,← pathName_endpoints,pathName_subst,Category.assoc]
  rfl

theorem flatPathMap_pull :
    (flatPathMap (subst .flat A k) h (substitute a ((lock .flat).map k))
      (substitute b ((lock .flat).map k))).val = k ≫ (flatPathMap A h a b).val := by
  let A' := subst .flat A k
  let a' := substitute a ((lock .flat).map k)
  let b' := substitute b ((lock .flat).map k)
  let S := flatSource A h a b
  let S' := flatSource A' h a' b'
  let T := flatTarget A h a b
  let T' := flatTarget A' h a' b'
  refine Eq.trans ?_ (congrArg Subtype.val (S.lam_pull (T.pull S.projection) (flatBody A h a b) k))
  refine lam_of_variables S.d T.d S'.name (k ≫ S.name) (S'.projection ≫ T'.name)
    (S.lift k ≫ S.projection ≫ T.name) (flatBody A' h a' b')
    (substitute (flatBody A h a b) (S.lift k)) (flatSource_name A h a b k) ?_
  intro P f g fp fc
  dsimp only [flatBody,substitute,pathComparison]
  rw [onPaths_coord,onPaths_coord,← Category.assoc f,← Category.assoc (S.lift k),
    ← Category.assoc g]
  refine congrArg (· ≫ (smallAction .flat A h).val.left) ?_
  let Q := boundedFactor .flat A.d h
  apply pullback.hom_ext (f := Modal.Paths.endpoints A.d.p Q) (g := Identity.eval Q.q.hom)
  · change (_ ≫ _) ≫ (leftPath A.d.p Q).hom = (_ ≫ _) ≫ (leftPath A.d.p Q).hom
    rw [Category.assoc,Category.assoc,Category.assoc]
    refine Eq.trans (congrArg (f ≫ ·) (sourceMap_first .flat A' Q a' b')) ?_
    refine Eq.trans ?_ (congrArg (fun t => g ≫ S.lift k ≫ t)
      (sourceMap_first .flat A Q a b)).symm
    dsimp only [A',a',b']
    rw [pathName_subst]
    change f ≫ S'.projection ≫ k ≫ _ = g ≫ S.lift k ≫ S.projection ≫ _
    rw [Family.lift_projection_assoc,← Category.assoc]
    exact (congrArg (· ≫ k ≫ pathName .flat A a b) fp).trans (Category.assoc _ _ _)
  · change (_ ≫ _) ≫ toPath A.d.p Q = (_ ≫ _) ≫ toPath A.d.p Q
    rw [Category.assoc,Category.assoc,Category.assoc]
    refine Eq.trans (congrArg (f ≫ ·) (sourceMap_second .flat A' Q a' b')) ?_
    refine Eq.trans ?_ (congrArg (fun t => g ≫ S.lift k ≫ t)
      (sourceMap_second .flat A Q a b)).symm
    exact fc.trans (congrArg (g ≫ ·) (S.lift_coord k).symm)

end Context.Locked
end RSTT.Triangulated
