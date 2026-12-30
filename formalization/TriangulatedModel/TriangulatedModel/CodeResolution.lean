import TriangulatedModel.CodeBox
import TriangulatedModel.PresentedArrow

/-!
# Resolved extensions obtained from the same universe factorization

The chosen small replacement of a display is formed by
pullback. Resolving the generic fibration once and retaining
this particular choice gives an isomorphism of comprehensions.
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


open RSTT.LICS
namespace Context.Locked.Transport
open ModeAction Universe.Split
variable {Γ Δ : Cubes.{u+1}} (μ : Mode)
    (A : Family ((lock μ).obj Γ)) (h : A.d.Bounded)


abbrev common := Modal.smallFactor (stable μ) (bounded μ)

def project (D : Display.{u+1}) (b : D.Bounded) :
    (boundedFactor μ D b).q.left ⟶ (common.{u} μ).q.left :=
  second (Modal.context (read μ) (D.name b)) (common μ).q

theorem project_square (D : Display.{u+1}) (b : D.Bounded) :
    IsPullback (project μ D b) (boundedFactor μ D b).q.hom
      (common μ).q.hom ((read μ).map (D.name b)) :=
  (IsPullback.of_hasPullback _ _).flip

theorem project_intro (D : Display.{u+1}) (b : D.Bounded) :
    (boundedFactor μ D b).i.left ≫ project μ D b =
      (read μ).map (D.tag b) ≫ (common μ).i.left := by
  let c := Modal.context (read μ) (D.name b)
  let s := ((D.names b).map (read μ)).flip
  change (s.isoPullback.hom ≫ ((act (common μ).i).app c).left) ≫
    second c (common μ).q = _
  rw [Category.assoc,act_second,← Category.assoc]
  exact congrArg (· ≫ (common μ).i.left) s.isoPullback_hom_snd

abbrev commonBox := boxAt μ (coded μ A h) (common μ)

def presentation : Presents (commonBox μ A h) (Over.mk (smallBox μ A h).projection) :=
  ⟨(smallBox μ A h).coord ≫ project μ A.d h,by
    change IsPullback _ _ (common μ).q.hom (name μ (coded μ A h))
    rw [name_eq]
    exact (smallBox μ A h).square.paste_horiz (project_square μ A.d h)⟩

def commonIso : (smallBox μ A h).total ≅ (commonBox μ A h).total :=
  (presentation μ A h).toTotal

theorem common_promote :
    promote μ A (boundedFactor μ A.d h) ≫ (commonIso μ A h).hom =
      (raw μ A h).hom ≫ promote μ (coded μ A h) (common μ) := by
  apply (commonBox μ A h).square.hom_ext
  · rw [Category.assoc,commonIso,Presents.value,Category.assoc,promote_snd,raw_coord_assoc]
    change _ ≫ (smallBox μ A h).coord ≫ project μ A.d h = _
    rw [promote_snd_assoc,project_intro]
  · rw [Category.assoc,commonIso,Presents.projection,Category.assoc,promote_fst,raw_projection]
    exact promote_fst _ _ _

def commonValue (x : (smallBox μ A h).Value) : (commonBox μ A h).Value :=
  ⟨x.val ≫ project μ A.d h,by
    change _ ≫ (common μ).q.hom = name μ (coded μ A h)
    rw [Category.assoc,(project_square μ A.d h).w,← Category.assoc,name_eq]
    exact congrArg (· ≫ _) x.2⟩

theorem common_intro (x : A.Value) :
    commonValue μ A h (introAt μ A (boundedFactor μ A.d h) x) =
      introAt μ (coded μ A h) (common μ) (A.quoteTerm h x) := by
  apply Subtype.ext
  change ((adj μ).homEquiv _ _ x.val ≫ (boundedFactor μ A.d h).i.left) ≫ project μ A.d h =
    (adj μ).homEquiv _ _ (x.val ≫ A.d.tag h) ≫ (common μ).i.left
  rw [Category.assoc,project_intro,Adjunction.homEquiv_naturality_right,Category.assoc]

theorem common_change (x : (smallBox μ A h).Value) (k : Δ ⟶ Γ) :
    (commonValue μ (subst μ A k) h (rebase μ A (boundedFactor μ A.d h) k x)).val =
      k ≫ (commonValue μ A h x).val := Category.assoc _ _ _

end Context.Locked.Transport
end RSTT.Triangulated
