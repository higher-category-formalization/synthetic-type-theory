import TriangulatedModel.SimplicialSum

/-!
# Classification by the sum with the interval predicate

The generic display is a localized fibration. It classifies exactly
small localized fibrations and decodes the map from the reflected
universe as the reflection of the generic family.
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


namespace Simplicial.Codes
open Universe

local instance : Fibration generic.{u} := Universe.fibration


theorem comparison : ∃ i : Reflect.Codes.space.{u} ⟶ graph, i ≫ right = 𝟙 _ := by
  have : Cofibration (initial.to Reflect.Codes.space.{u}) := (cof_iff _).mpr inferInstance
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp right_trivial.{u}
  have sq : CommSq (initial.to _) (initial.to Reflect.Codes.space.{u}) right (𝟙 _) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_right⟩

def fromUnit := comparison.{u}.choose ≫ left

theorem fromUnit_over : fromUnit.{u} ≫ forget = Reflect.Codes.forget := by
  unfold fromUnit
  rw [Category.assoc,show left.{u} ≫ forget = right ≫ Reflect.Codes.forget from pullback.condition,
    ← Category.assoc,comparison.{u}.choose_spec,Category.id_comp]

theorem fromUnit_weak : WeakEquivalence fromUnit.{u} := by
  have := ((mem_trivialFibrations_iff _).mp left_trivial.{u}).2
  have := ((mem_trivialFibrations_iff _).mp right_trivial.{u}).2
  have : WeakEquivalence comparison.{u}.choose :=
    weakEquivalence_of_postcomp_of_fac comparison.choose_spec
  unfold fromUnit
  infer_instance

variable {D A : Cubes.{u+1}} {d : D ⟶ A} {k : D ⟶ Total.{u}} {a : A ⟶ Universe.U.{u}}

theorem named (s : IsPullback k d generic a) :
    (∃ b : A ⟶ space.{u}, b ≫ forget = a) ↔ Reflect.Model.fib d := by
  have : Fibration d :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback s (mem_fibrations generic))
  rw [Reflect.Model.fib_iff,Reflect.localized,and_iff_right this]
  exact Family.substituted s

theorem recognize (d : D ⟶ A) :
    (∃ (b : A ⟶ space.{u}) (t : D ⟶ pullback forget generic), IsPullback t d display b) ↔
      IsSmall d ∧ Reflect.Model.fib d := by
  let q := (IsPullback.of_hasPullback forget.{u} generic).flip
  constructor
  · rintro ⟨b,t,s⟩
    exact ⟨((recognized _).mp (display_code.pull s)).1,(named (s.paste_horiz q)).mp ⟨b,rfl⟩⟩
  · rintro ⟨m,h⟩
    have := ((Reflect.localized _).mp ((Reflect.Model.fib_iff _).mp h)).1
    obtain ⟨a,k,s⟩ := (recognized d).mpr ⟨m,this⟩
    obtain ⟨b,e⟩ := (named s).mpr h
    have w : k ≫ generic = (d ≫ b) ≫ forget := by rw [Category.assoc,e,s.w]
    refine ⟨b,q.lift k (d ≫ b) w,IsPullback.of_right ?_ (q.lift_snd _ _ _) q⟩
    rw [q.lift_fst,e]
    exact s

def hat := Reflect.Codes.hat.{u} ≫ fromUnit
def reflect := Reflect.η.app Universe.U.{u} ≫ hat

def tag : pullback Reflect.Codes.forget.{u} generic ⟶ pullback forget generic :=
  pullback.lift (Reflect.Codes.display ≫ fromUnit) (pullback.snd _ _)
    (by rw [Category.assoc,fromUnit_over];exact pullback.condition)

theorem tag_square : IsPullback tag.{u} Reflect.Codes.display display fromUnit := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback forget.{u} generic).flip
  rw [fromUnit_over]
  unfold tag
  rw [pullback.lift_snd]
  exact (IsPullback.of_hasPullback Reflect.Codes.forget.{u} generic).flip

theorem hat_square :
    IsPullback (Reflect.Codes.imageTag.{u} ≫ tag) (Reflect.L.map generic) display hat :=
  Reflect.Codes.image_square.paste_horiz tag_square

theorem decode (s : IsPullback k d generic a) :
    IsPullback (Reflect.change s ≫ Reflect.Codes.tag ≫ tag)
      (Reflect.family d).hom display (a ≫ reflect) :=
  (Reflect.change_square s).paste_horiz ((Reflect.square generic).paste_horiz hat_square)

end Simplicial.Codes
end RSTT.Triangulated
