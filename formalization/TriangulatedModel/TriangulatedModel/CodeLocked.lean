import TriangulatedModel.Box
import TriangulatedModel.CodeTransport

/-!
# A classified family under an arbitrary annotation

The raw annotated extension is a pullback of the right adjoint
of a display. It carries the comparison isomorphism without
requiring the right adjoint to preserve injective fibrations.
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


abbrev coded := decode (A.classify h)

theorem name_eq :
    name μ (coded μ A h) = name μ A ≫ (read μ).map (A.d.name h) :=
  (adj μ).homEquiv_naturality_right A.name _

theorem raw_square :
    IsPullback (coord μ A ≫ (read μ).map (A.d.tag h)) (projection μ A)
      ((read μ).map Universe.generic) (name μ (coded μ A h)) := by
  rw [name_eq]
  exact (square μ A).paste_horiz ((A.d.names h).map (read μ))

def raw : total μ A ≅ total μ (coded μ A h) := (raw_square μ A h).flip.isoPullback

@[reassoc] theorem raw_projection :
    (raw μ A h).hom ≫ projection μ (coded μ A h) = projection μ A :=
  (raw_square μ A h).flip.isoPullback_hom_fst

@[reassoc] theorem raw_coord :
    (raw μ A h).hom ≫ coord μ (coded μ A h) = coord μ A ≫ (read μ).map (A.d.tag h) :=
  (raw_square μ A h).flip.isoPullback_hom_snd

theorem newest_eq :
    (lock μ).map (raw μ A h).hom ≫ (newest μ (coded μ A h)).val =
      (newest μ A).val ≫ A.d.tag h := by
  apply ((adj μ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right]
  change _ ≫ (adj μ).homEquiv _ _ (((adj μ).homEquiv _ _).symm _) =
    (adj μ).homEquiv _ _ (((adj μ).homEquiv _ _).symm _) ≫ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,raw_coord]

theorem graph_eq (s : A.Value) :
    graph μ A s ≫ (raw μ A h).hom = graph μ (coded μ A h) (A.quoteTerm h s) := by
  apply (square μ _).hom_ext
  · rw [Category.assoc,raw_coord,graph_coord_assoc,graph_coord]
    exact ((adj μ).homEquiv_naturality_right s.val (A.d.tag h)).symm
  · rw [Category.assoc,raw_projection,graph_projection,graph_projection]

variable (k : Δ ⟶ Γ)

theorem reindexed :
    name μ (coded μ (subst μ A k) h) = k ≫ name μ (coded μ A h) := by
  rw [name_eq,name_subst,name_eq,Category.assoc];rfl

def codedLift : total μ (coded μ (subst μ A k) h) ⟶ total μ (coded μ A h) :=
  pullback.lift (projection μ _ ≫ k) (coord μ _) (by
    rw [Category.assoc,← reindexed]
    exact (square μ _).w.symm)

theorem natural :
    lift μ A k ≫ (raw μ A h).hom =
      (raw μ (subst μ A k) h).hom ≫ codedLift μ A h k := by
  apply (square μ _).hom_ext
  · rw [Category.assoc,raw_coord,lift_coord_assoc,Category.assoc]
    exact ((raw_coord μ (subst μ A k) h).symm.trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm))
  · rw [Category.assoc,raw_projection,lift_projection,Category.assoc]
    exact (raw_projection_assoc μ (subst μ A k) h k).symm.trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)

end Context.Locked.Transport
end RSTT.Triangulated
