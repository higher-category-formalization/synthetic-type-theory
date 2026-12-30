import TriangulatedModel.FamilyParameters

/-!
# From the internal comparison to all vertical mapping spaces

A vertical lifting problem amounts to extending along the product
of a cover and a parameter mono, with prescribed projection. The
result detects relative locality over an arbitrary context.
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


open MonoidalCategory CartesianMonoidalCategory
namespace Simplicial.Family
variable {B X U V : Cubes.{u}} (p : X ⟶ B)

open Relative

theorem to_simp (h : trivialFibrations _ (comparison p).left) : Relative.IsSimp p := by
  intro U V k mk i j c
  suffices t : trivialFibrations _ (test k p) from (mem_trivialFibrations_iff _).mp t |>.2
  rw [← cofibrations_rlp]
  intro K L v hv
  have : Mono (RSTT.Triangulated.constant.map v) := (NatTrans.mono_iff_mono_app _).mpr fun _ => hv
  constructor
  intro a b sq
  let m := (family V X K).symm a
  let n := (family U X L).symm (b ≫ first k p)
  let d := (family V B L).symm (b ≫ second k p)
  have fm : family V X K m = a := Equiv.apply_symm_apply _ _
  have fn : family U X L n = b ≫ first k p := Equiv.apply_symm_apply _ _
  have fd : family V B L d = b ≫ second k p := Equiv.apply_symm_apply _ _
  have w : k ▷ RSTT.Triangulated.constant.obj K ≫ m = U ◁ RSTT.Triangulated.constant.map v ≫ n := by
    apply (family U X K).injective
    rw [← Test.family_pre,fm,← test_first k p,← Category.assoc,sq.w,Category.assoc,← fn]
    exact ((parameters U).homEquiv_naturality_left v n).symm
  have l : m ≫ p = V ◁ RSTT.Triangulated.constant.map v ≫ d := by
    apply (family V B K).injective
    refine ((parameters V).homEquiv_naturality_right m p).trans ?_
    change family V X K m ≫ (mapping V).map p = _
    rw [fm,← test_second k p,← Category.assoc,sq.w,Category.assoc,← fd]
    exact ((parameters V).homEquiv_naturality_left v d).symm
  have r : n ≫ p = k ▷ RSTT.Triangulated.constant.obj L ≫ d := by
    apply (family U B L).injective
    refine ((parameters U).homEquiv_naturality_right n p).trans ?_
    change family U X L n ≫ (mapping U).map p = _
    rw [fn,← Test.family_pre,fd,Category.assoc,Category.assoc]
    exact congrArg (b ≫ ·) pullback.condition
  obtain ⟨g,a',b',d'⟩ := tensor_extend p h c (RSTT.Triangulated.constant.map v) m n d l r w
  refine CommSq.HasLift.mk' ⟨family V X L g,?_,?_⟩
  · exact ((parameters V).homEquiv_naturality_left v g).symm.trans
      ((congrArg (family V X K) a').trans fm)
  · apply pullback.hom_ext
    · change _ ≫ first k p = _
      rw [Category.assoc,test_first,Test.family_pre,b',fn]
    · change _ ≫ second k p = _
      rw [Category.assoc,test_second]
      exact ((parameters V).homEquiv_naturality_right g p).symm.trans
        ((congrArg (family V B L) d').trans fd)

theorem criterion [Fibration p] :
    WeakEquivalence (comparison p).left ↔ Reflect.Local p :=
  ⟨fun w => (Relative.criterion p).mp
    (to_simp p ((mem_trivialFibrations_iff _).mpr ⟨comparison_fib p,w⟩)),
   fun h => ((mem_trivialFibrations_iff _).mp (trivial_of_local p h)).2⟩

end Simplicial.Family
end RSTT.Triangulated
