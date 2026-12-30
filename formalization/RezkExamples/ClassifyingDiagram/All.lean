import ClassifyingDiagram.Cut
import ClassifyingDiagram.Underlying

/-!
# All finite pointed sets

The small skeleton is equivalent, as an ordinary category, to the
category obtained by the object restriction of the set classifier.
The comparison respects the underlying set. Independently, the
classifying diagram of the large category carries its own left
fibration at the larger universe level.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped _root_.Simplicial MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace Pointed
open RSTT.Simplicial.Transfer.FinStar

abbrev All := Small Bridge.allSets

def embed : Size ⥤ All where
  obj x := ⟨Bridge.standard x.count⟩
  map f := ⟨⟨Based.act f,Based.fixed f⟩⟩

def full : embed.FullyFaithful where
  preimage f := ⟨f.down.val,f.down.property⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem covers (A : All) : ∃ s, Nonempty (embed.obj s ≅ A) := by
  obtain ⟨n,f,⟨i⟩⟩ := Bridge.essentiallySurjective A.val
  exact ⟨⟨n⟩,⟨⟨⟨f⟩,⟨i.back⟩,congrArg ULift.up i.left,congrArg ULift.up i.right⟩⟩⟩

def equivalence : Size ≌ All := by
  letI : embed.IsEquivalence := ⟨full.faithful,full.full,⟨covers⟩⟩
  exact embed.asEquivalence

abbrev Val (A : All) := ULift.{1} (ModalFin.decode.fiber A.val)

def allUnderlying : SetFamily All where
  el := Val
  act f x := ⟨f.down.val x.down⟩
  unit _ _ := rfl
  comp _ _ _ := rfl

theorem respects {s t : Size} (f : s ⟶ t) (x : Elem s) :
    (allUnderlying.act (embed.map f) (ULift.up x)).down = move f x :=
  (Bridge.transport f x).symm

def allIdentify (A : All) : (embed.obj one ⟶ A) ≃ Val A where
  toFun f := ⟨f.down.val (1 : V 1)⟩
  invFun x := ⟨⟨fun i : V 1 => if i = 0 then A.val.val.2 else x.down, rfl⟩⟩
  left_inv f := by
    apply ULift.ext
    apply Subtype.ext
    funext i
    change V 1 at i
    rcases ((show ∀ j : V 1, j = 0 ∨ j = 1 by decide) i) with rfl | rfl
    · exact f.down.property.symm
    · rfl
  right_inv _ := rfl

def allNames : Names (embed.obj one) allUnderlying where
  identify := allIdentify
  natural _ _ := rfl

theorem all_complete : IsCompleteSegalSpaceSpec (diagram All) :=
  Cut.complete_cut ModalFin.decode

theorem all_left : IsReedyLeftFibration (onFunctor (drop allUnderlying)) :=
  allNames.left

theorem all_over :
    allNames.comparison.hom ≫ onFunctor (drop allUnderlying) =
      projection (embed.obj one) := allNames.over_base

end Pointed

end
end RSTT.ClassifyingDiagram
