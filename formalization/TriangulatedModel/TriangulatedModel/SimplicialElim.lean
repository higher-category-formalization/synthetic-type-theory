import TriangulatedModel.MotiveName

/-!
# Dependent elimination in the split model

The result and computation are both actual terms. The motive
comes with a proof of its simpliciality in the reflected context.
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

def entry : A.total ⟶ (source A.d M.d).total :=
  argument A M h a ≫ (context A.d M.d).inv

theorem entry_first : entry A M h a ≫ (source A.d M.d).projection =
    A.projection ≫ label A M h a := by
  rw [entry,← context_fst,Category.assoc,Iso.inv_hom_id_assoc,argument_first]

theorem entry_second : entry A M h a ≫ (source A.d M.d).coord = A.coord := by
  have l : entry A M h a ≫ (original A.d M.d).lift (forget A.d M.d) =
      forward A M h := by
    rw [entry,← context_snd,Category.assoc,Iso.inv_hom_id_assoc,argument_second]
  rw [← forward_second A M h,← l,Category.assoc,Family.lift_coord]

theorem entry_value : entry A M h a ≫ (premise A.d M.d).val = a.val := by
  change (argument A M h a ≫ (context A.d M.d).inv) ≫ (context A.d M.d).hom ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,argument_ev,branch_second]

def exit : A.reflection.total ⟶ (target A.d M.d).total :=
  pullback.lift (A.reflection.projection ≫ label A M h a) A.reflection.coord (by
    change _ ≫ forget A.d M.d ≫ (original A.d M.d).name = _
    rw [Category.assoc,← Category.assoc (label _ _ _ _),label_base,encode_base]
    exact A.reflection.square.w.symm)

theorem exit_first : exit A M h a ≫ (target A.d M.d).projection =
    A.reflection.projection ≫ label A M h a := pullback.lift_fst _ _ _

theorem exit_second : exit A M h a ≫ (target A.d M.d).coord = A.reflection.coord :=
  pullback.lift_snd _ _ _

theorem exit_name : exit A M h a ≫ name A.d M.d = back A M h := by
  apply (original A.d M.d).reflection.square.hom_ext
  · rw [Category.assoc,name,Family.lift_coord,back_second]
    exact exit_second A M h a
  · rw [Category.assoc,name,Family.lift_projection,← Category.assoc,back_first]
    exact (congrArg (· ≫ forget A.d M.d) (exit_first A M h a)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (label_base A M h a)))

theorem entry_exit : entry A M h a ≫ (source A.d M.d).insertion =
    A.insertion ≫ exit A M h a := by
  apply (target A.d M.d).square.hom_ext
  · rw [Category.assoc A.insertion,exit_second,A.insertion_coord]
    change (_ ≫ _) ≫ (source A.d M.d).reflection.coord = _
    rw [Category.assoc,Family.insertion_coord,← Category.assoc,entry_second]
    rfl
  · rw [Category.assoc A.insertion,exit_first,A.insertion_projection_assoc]
    change (_ ≫ _) ≫ (source A.d M.d).reflection.projection = _
    rw [Category.assoc,Family.insertion_projection,entry_first]

def elim : M.Value :=
  ⟨exit A M h a ≫ (extend A.d M.d).val,by
    rw [Category.assoc,extend_over,← Category.assoc,exit_name,back_motive]⟩

def beta : ((M.pull A.insertion).identity (substitute (elim A M h a) A.insertion) a).Value :=
  ⟨entry A M h a ≫ (compute A.d M.d).val,by
    change (_ ≫ _) ≫ Identity.eval M.d.p = pullback.lift _ _ _
    apply pullback.hom_ext
    · rw [pullback.lift_fst,Category.assoc,Category.assoc]
      change _ ≫ _ ≫ Contracts.src M.d.p = _
      rw [compute_left,← Category.assoc,entry_exit,Category.assoc]
      rfl
    · rw [pullback.lift_snd,Category.assoc,Category.assoc]
      change _ ≫ _ ≫ Contracts.tgt M.d.p = _
      rw [compute_right,entry_value]⟩

end Reflection
end Context
end RSTT.Triangulated
