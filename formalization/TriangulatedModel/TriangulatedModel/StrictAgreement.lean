import TriangulatedModel.StrictBridge

/-!
# A dependent path comparing both counits

Both sections restrict to the same arrow on the annotated
context. Extend reflexivity along inclusion. This retains the
computation on all annotated parameters.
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


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

namespace Bridge
variable (G : World.{u+1}) (A : Fam G.lock) (h : A.d.Bounded)


abbrev over := (A.pull G.unit).pull (input G A h)

def evaluated : (over G A h).Value :=
  ⟨bridge G A h ≫ (G.counit A).val,by
    erw [Category.assoc,(G.counit A).2]
    exact projection_assoc G A h (G.unit ≫ A.name)⟩

def bounded : (over G A h).Value :=
  ⟨(G.original A h).coord ≫ Locked.extract A.d h,by
    change (_ ≫ _) ≫ A.d.p = input G A h ≫ G.unit ≫ A.name
    rw [Category.assoc,Locked.extract,(Locked.expose A.d h).choose_spec.2]
    have e : (G.original A h).coord ≫ (small A h).q.hom = input G A h ≫ G.name A.name :=
      (G.original A h).square.w
    change (G.original A h).coord ≫ (small A h).q.hom ≫ _ = _
    rw [← Category.assoc,e,Category.assoc]
    exact congrArg (input G A h ≫ ·) (G.forget_name A.name)⟩

theorem agree :
    substitute (bounded G A h) (inclusion G A h) =
      substitute (evaluated G A h) (inclusion G A h) := by
  apply Subtype.ext
  change inclusion G A h ≫ (G.original A h).coord ≫ Locked.extract A.d h =
    inclusion G A h ≫ bridge G A h ≫ (G.counit A).val
  have e : inclusion G A h ≫ (G.original A h).coord =
      Locked.coord .flat (G.opened A) ≫ (small A h).i.left :=
    Locked.promote_snd .flat (G.opened A) (small A h)
  rw [enter_assoc,← Category.assoc,e,Category.assoc]
  exact (congrArg (Locked.coord .flat (G.opened A) ≫ ·)
    (Locked.expose A.d h).choose_spec.1).trans (G.extract_include A).symm

abbrev paths := (over G A h).identity (bounded G A h) (evaluated G A h)
abbrev point := substitute (bounded G A h) (inclusion G A h)

def refl : ((paths G A h).pull (inclusion G A h)).Value := by
  unfold paths
  rw [← Family.identity_pull,← agree]
  exact ((over G A h).pull _).refl _

def path : (paths G A h).Value :=
  G.recBox A (small A h) _ (refl G A h)

theorem path_beta : substitute (path G A h) (inclusion G A h) = refl G A h :=
  G.recBox_beta A (small A h) _ (refl G A h)

end Bridge

end World
end StrictFlat
end Context
end RSTT.Triangulated
