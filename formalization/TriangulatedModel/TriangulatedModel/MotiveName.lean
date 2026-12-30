import TriangulatedModel.UniversalMotive

/-!
# Naming the data of a simplicial elimination problem

A context maps to the universal parameter by encoding the motive
with its witness and transposing the branch over the original type.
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

namespace Reflection
variable {Γ Δ : Cubes.{u}} (A : Family Γ) (M : Family A.reflection.total)
    (h : M.isSimp.Value) (a : (M.pull A.insertion).Value)

abbrev names : Family A.reflection.total := ⟨proven M.d,h.val⟩
abbrev encode := A.reflection.encode (names A M h)
abbrev back := A.reflection.input (names A M h)

theorem encode_base :
    encode A M h ≫ (original A.d M.d).name = A.name := Family.encode_base _ _

theorem back_first :
    back A M h ≫ (original A.d M.d).reflection.projection =
      A.reflection.projection ≫ encode A M h := Family.input_fst _ _

theorem back_second :
    back A M h ≫ (original A.d M.d).reflection.coord = A.reflection.coord :=
  Family.input_snd _ _

theorem back_motive : back A M h ≫ (motive A.d M.d).name = M.name := by
  change back A M h ≫ read A.d M.d ≫ M.d.isSimp.p = _
  have eq : back A M h ≫ read A.d M.d = h.val := Family.input_read _ _
  rw [← Category.assoc,eq]
  exact h.2

def forward : A.total ⟶ (original A.d M.d).total :=
  pullback.lift (A.projection ≫ encode A M h) A.coord (by
    rw [Category.assoc,encode_base]; exact A.square.w.symm)

theorem forward_first :
    forward A M h ≫ (original A.d M.d).projection = A.projection ≫ encode A M h :=
  pullback.lift_fst _ _ _

theorem forward_second :
    forward A M h ≫ (original A.d M.d).coord = A.coord :=
  pullback.lift_snd _ _ _

theorem forward_square : IsPullback (forward A M h) A.projection
    (original A.d M.d).projection (encode A M h) := by
  refine IsPullback.of_right ?_ (forward_first A M h) (original A.d M.d).square
  rw [forward_second,encode_base]
  exact A.square

theorem forward_enter : forward A M h ≫ (original A.d M.d).insertion =
    A.insertion ≫ back A M h := by
  apply (original A.d M.d).reflection.square.hom_ext
  · rw [Category.assoc,Family.insertion_coord,← Category.assoc,forward_second,
      Category.assoc,back_second,A.insertion_coord]
  · rw [Category.assoc,Family.insertion_projection,forward_first,Category.assoc,back_first,
      A.insertion_projection_assoc]

def branch : A.total ⟶ (condition A.d M.d).total :=
  pullback.lift (forward A M h) a.val (by
    change _ ≫ (original A.d M.d).insertion ≫ (motive A.d M.d).name = a.val ≫ M.d.p
    rw [← Category.assoc,forward_enter,Category.assoc,back_motive]
    exact a.2.symm)

theorem branch_first : branch A M h a ≫ (condition A.d M.d).projection =
    forward A M h := pullback.lift_fst _ _ _

theorem branch_second : branch A M h a ≫ (condition A.d M.d).coord =
    a.val := pullback.lift_snd _ _ _

theorem unique : ∃! z : Γ ⟶ branches A.d M.d, z ≫ forget A.d M.d = encode A M h ∧
    ∃ k, k ≫ pullback.fst (forget A.d M.d) (original A.d M.d).projection = A.projection ≫ z ∧
      k ≫ pullback.snd _ _ = forward A M h ∧
      k ≫ Products.ev (original A.d M.d).projection (condition A.d M.d).projection =
        branch A M h a :=
  Products.universal _ _ (forward_square A M h) _ (branch_first A M h a)

def label := (unique A M h a).exists.choose
theorem label_base : label A M h a ≫ forget A.d M.d = encode A M h :=
  (unique A M h a).exists.choose_spec.1

def argument := (unique A M h a).exists.choose_spec.2.choose
theorem argument_first :
    argument A M h a ≫ pullback.fst _ _ = A.projection ≫ label A M h a :=
  (unique A M h a).exists.choose_spec.2.choose_spec.1
theorem argument_second : argument A M h a ≫ pullback.snd _ _ = forward A M h :=
  (unique A M h a).exists.choose_spec.2.choose_spec.2.1
theorem argument_ev : argument A M h a ≫
    Products.ev (original A.d M.d).projection (condition A.d M.d).projection = branch A M h a :=
  (unique A M h a).exists.choose_spec.2.choose_spec.2.2

end Reflection
end Context
end RSTT.Triangulated
