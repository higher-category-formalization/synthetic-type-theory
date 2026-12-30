import TriangulatedModel.ModeRigidity

/-!
# Composition of locks and keys

All identity, associativity and exchange diagrams commute. This uses
uniqueness for the concrete natural transformations on the diagrams,
including the comparisons involving reversal and codiscrete diagrams.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

namespace ModeAction
variable {μ ν ξ α β : Mode}

theorem key_id (μ : Mode) : key.{u} (Mode.refl μ) = 𝟙 _ :=
  lock_thin (Mode.refl μ) _ _

theorem key_comp (h : Cell μ ν) (k : Cell ν ξ) :
    key.{u} (Mode.trans h k) = key k ≫ key h :=
  lock_thin (Mode.trans h k) _ _

theorem change_id (μ : Mode) : change.{u} (Mode.refl μ) = 𝟙 _ :=
  thin (Mode.refl μ) _ _

theorem change_comp (h : Cell μ ν) (k : Cell ν ξ) :
    change.{u} (Mode.trans h k) = change h ≫ change k :=
  thin (Mode.trans h k) _ _

theorem change_horiz (h : Cell μ ν) (k : Cell α β) :
    (compose.{u} μ α).hom ≫ change (Mode.horiz h k) =
      Functor.whiskerRight (change k) (read μ) ≫
      Functor.whiskerLeft (read β) (change h) ≫ (compose ν β).hom := by
  apply (cancel_epi (compose μ α).inv).mp
  exact thin (Mode.horiz h k) _ _

theorem key_horiz (h : Cell μ ν) (k : Cell α β) :
    (compLock.{u} ν β).hom ≫ key (Mode.horiz h k) =
      Functor.whiskerRight (key h) (lock β) ≫
      Functor.whiskerLeft (lock μ) (key k) ≫ (compLock μ α).hom := by
  apply (cancel_epi (compLock ν β).inv).mp
  exact lock_thin (Mode.horiz h k) _ _

theorem read_assoc (ν μ ξ : Mode) :
    Functor.whiskerRight (compose.{u} μ ξ).hom (read ν) ≫ (compose ν (μ ⋆ ξ)).hom =
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (read ξ) (compose ν μ).hom ≫
      (compose (ν ⋆ μ) ξ).hom ≫ eqToHom (congrArg read (Mode.assoc ν μ ξ)) := by
  apply (cancel_epi (Functor.isoWhiskerRight (compose μ ξ) (read ν)).inv).mp
  apply (cancel_epi (compose ν (μ ⋆ ξ)).inv).mp
  exact thin (Mode.refl _) _ _

theorem lock_assoc (ν μ ξ : Mode) :
    Functor.whiskerRight (compLock.{u} ν μ).hom (lock ξ) ≫
      (compLock (ν ⋆ μ) ξ).hom ≫ eqToHom (congrArg lock (Mode.assoc ν μ ξ)) =
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (lock ν) (compLock μ ξ).hom ≫
      (compLock ν (μ ⋆ ξ)).hom := by
  apply (cancel_epi (Functor.isoWhiskerRight (compLock ν μ) (lock ξ)).inv).mp
  apply (cancel_epi (compLock (ν ⋆ μ) ξ).inv).mp
  exact lock_thin (.inr (.inr (Mode.assoc ν μ ξ).symm)) _ _

theorem lock_plain_left (μ : Mode) :
    (compLock.{u} .plain μ).hom = (lock μ).leftUnitor.hom := by
  apply (cancel_epi (lock μ).leftUnitor.inv).mp
  exact lock_thin (Mode.refl _) _ _

theorem lock_plain_right (μ : Mode) :
    (compLock.{u} μ .plain).hom ≫ eqToHom (congrArg lock (Mode.right μ)) =
      (lock μ).rightUnitor.hom := by
  apply (cancel_epi (lock μ).rightUnitor.inv).mp
  exact lock_thin (Mode.refl _) _ _

theorem read_plain_left (μ : Mode) :
    (compose.{u} .plain μ).hom = (read μ).rightUnitor.hom := by
  apply (cancel_epi (read μ).rightUnitor.inv).mp
  exact thin (Mode.refl _) _ _

theorem read_plain_right (μ : Mode) :
    (compose.{u} μ .plain).hom ≫ eqToHom (congrArg read (Mode.right μ)) =
      (read μ).leftUnitor.hom := by
  apply (cancel_epi (read μ).leftUnitor.inv).mp
  exact thin (Mode.refl _) _ _

end ModeAction
end RSTT.Triangulated.Context
