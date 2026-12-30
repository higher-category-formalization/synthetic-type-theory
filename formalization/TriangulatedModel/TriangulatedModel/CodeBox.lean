import TriangulatedModel.CodeLocked
import TriangulatedModel.BoundedPaths

/-!
# Comparing resolved boxes through a universe name

Choose a comparison on the local display. This makes its action
on terms stable under substitution. It is a weak equivalence on
comprehensions, and commutes exactly with introduction.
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

abbrev GenericFactor :=
  Replacement (Over.mk ((read μ).map Universe.generic.{u}))

section
variable (D : Display.{u+1}) (b : D.Bounded)
    (R : Replacement (Over.mk ((read μ).map D.p))) (S : GenericFactor.{u} μ)

theorem square : CommSq ((read μ).map (D.tag b) ≫ S.i.left) R.i.left S.q.hom
    (R.q.hom ≫ (read μ).map (D.name b)) := by
  constructor
  rw [Category.assoc,Over.w,← Category.assoc R.i.left,Over.w]
  exact ((D.names b).map (read μ)).w

instance : (square μ D b R S).HasLift := by
  have : Cofibration R.i.left := (cof_iff _).mpr inferInstance
  infer_instance

def changeDisplay : R.q.left ⟶ S.q.left := (square μ D b R S).lift

@[reassoc] theorem change_over :
    changeDisplay μ D b R S ≫ S.q.hom = R.q.hom ≫ (read μ).map (D.name b) :=
  (square μ D b R S).fac_right

@[reassoc] theorem change_intro :
    R.i.left ≫ changeDisplay μ D b R S = (read μ).map (D.tag b) ≫ S.i.left :=
  (square μ D b R S).fac_left

end

variable (R : Factor μ A) (S : GenericFactor.{u} μ)

def boxMap : (boxAt μ A R).total ⟶ (boxAt μ (coded μ A h) S).total :=
  pullback.lift (boxAt μ A R).projection ((boxAt μ A R).coord ≫ changeDisplay μ A.d h R S)
    (by
      change _ ≫ name μ (coded μ A h) = _ ≫ S.q.hom
      rw [name_eq,Category.assoc,change_over,← Category.assoc]
      exact congrArg (· ≫ _) (boxAt μ A R).square.w.symm)

@[reassoc] theorem box_projection :
    boxMap μ A h R S ≫ (boxAt μ (coded μ A h) S).projection = (boxAt μ A R).projection :=
  pullback.lift_fst _ _ _

@[reassoc] theorem box_coord :
    boxMap μ A h R S ≫ (boxAt μ (coded μ A h) S).coord =
      (boxAt μ A R).coord ≫ changeDisplay μ A.d h R S :=
  pullback.lift_snd _ _ _

theorem promote_eq :
    promote μ A R ≫ boxMap μ A h R S =
      (raw μ A h).hom ≫ promote μ (coded μ A h) S := by
  apply (boxAt μ (coded μ A h) S).square.hom_ext
  · rw [Category.assoc,box_coord,promote_snd_assoc,change_intro,
      Category.assoc,promote_snd,raw_coord_assoc]
  · rw [Category.assoc,box_projection,promote_fst,Category.assoc,promote_fst,raw_projection]

theorem box_weak : WeakEquivalence (boxMap μ A h R S) := by
  have : WeakEquivalence (promote μ A R) := (weakEquivalence_iff _).mpr (promote_trivial μ A R).2
  have : WeakEquivalence (promote μ (coded μ A h) S) :=
    (weakEquivalence_iff _).mpr (promote_trivial μ (coded μ A h) S).2
  rw [← weakEquivalence_precomp_iff (promote μ A R),promote_eq]
  infer_instance

def move (x : (boxAt μ A R).Value) : (boxAt μ (coded μ A h) S).Value :=
  ⟨x.val ≫ changeDisplay μ A.d h R S,by
    change _ ≫ S.q.hom = name μ (coded μ A h)
    rw [Category.assoc,change_over,← Category.assoc,name_eq]
    exact congrArg (· ≫ _) x.2⟩

theorem move_intro (s : A.Value) :
    move μ A h R S (introAt μ A R s) =
      introAt μ (coded μ A h) S (A.quoteTerm h s) := by
  apply Subtype.ext
  change ((adj μ).homEquiv _ _ s.val ≫ R.i.left) ≫ changeDisplay μ A.d h R S =
    (adj μ).homEquiv _ _ (s.val ≫ A.d.tag h) ≫ S.i.left
  rw [Category.assoc,change_intro,Adjunction.homEquiv_naturality_right,Category.assoc]

theorem move_graph (x : (boxAt μ A R).Value) :
    (boxAt μ A R).graph x ≫ boxMap μ A h R S =
      (boxAt μ (coded μ A h) S).graph (move μ A h R S x) := by
  apply (boxAt μ (coded μ A h) S).square.hom_ext
  · rw [Category.assoc,box_coord,Family.graph_coord_assoc,Family.graph_coord];rfl
  · rw [Category.assoc,box_projection,Family.graph_projection,Family.graph_projection]

variable (k : Δ ⟶ Γ)

def rebase (x : (boxAt μ A R).Value) : (boxAt μ (subst μ A k) R).Value :=
  ⟨k ≫ x.val,(substitute x k).2.trans (name_subst μ A k).symm⟩

theorem move_change (x : (boxAt μ A R).Value) :
    (move μ (subst μ A k) h R S (rebase μ A R k x)).val = k ≫ (move μ A h R S x).val :=
  Category.assoc _ _ _

end Context.Locked.Transport
end RSTT.Triangulated
