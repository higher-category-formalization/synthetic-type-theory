import TriangulatedModel.DoubleCylinder

/-!
# Universe bounds for the double mapping cylinder

Every point lies over one of the two sides or the cylinder. Thus
smallness follows directly from the pointwise fibers, even when the
parameter object is large. The sharp replacement theorem then gives
a classified display with an acyclic comparison under every pullback.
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


namespace HomotopyPushout
open Universe Universe.Split


theorem joint_surjective {K L M N : Type u} {a : K ⟶ L} {b : K ⟶ M}
    {c : L ⟶ N} {d : M ⟶ N} (s : IsPushout a b c d) (x : N) :
    (∃ y, c y = x) ∨ (∃ z, d z = x) := by
  classical
  by_contra! h
  let k : N ⟶ ULift.{u} Bool := ↾fun z => ⟨decide (z = x)⟩
  let l : N ⟶ ULift.{u} Bool := ↾fun _ => ⟨false⟩
  have e : k = l := by
    apply s.hom_ext
    · apply ConcreteCategory.hom_ext
      intro y
      exact congrArg ULift.up (decide_eq_false (h.1 y))
    · apply ConcreteCategory.hom_ext
      intro z
      exact congrArg ULift.up (decide_eq_false (h.2 z))
  have g : decide (x = x) = false := congrArg ULift.down (ConcreteCategory.congr_hom e x)
  simp at g

variable {B : Cubes.{u+1}} {A X Y Z : Over B}

theorem small_glue {a : A ⟶ X} {b : A ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (s : IsPushout a b c d) (hx : IsSmall X.hom) (hy : IsSmall Y.hom) : IsSmall Z.hom := by
  intro j t
  have := hx j t
  have := hy j t
  let L : Fiber (raw.map X.hom) t → Fiber (raw.map Z.hom) t :=
    fun x => ⟨(raw.map c.left).app j x.val,by
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg raw.map (Over.w c)) j) x.val).trans x.2⟩
  let R : Fiber (raw.map Y.hom) t → Fiber (raw.map Z.hom) t :=
    fun y => ⟨(raw.map d.left).app j y.val,by
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg raw.map (Over.w d)) j) y.val).trans y.2⟩
  apply small_of_surjective (f := Sum.elim L R)
  intro z
  have q := (((Over.forget B).map_isPushout s).app j.1).app j.2
  rcases joint_surjective q z.val with ⟨x,e⟩|⟨y,e⟩
  · have w : (raw.map X.hom).app j x = t := by
      rw [← Over.w c]
      exact (congrArg ((raw.map Z.hom).app j) e).trans z.2
    exact ⟨.inl ⟨x,w⟩,Subtype.ext e⟩
  · have w : (raw.map Y.hom).app j y = t := by
      rw [← Over.w d]
      exact (congrArg ((raw.map Z.hom).app j) e).trans z.2
    exact ⟨.inr ⟨y,w⟩,Subtype.ext e⟩

theorem small_cyl (h : IsSmall A.hom) : IsSmall (cyl A).hom := by
  intro j t
  have := h j t
  have := small_pathWeight.{u} j.2
  let pack : Fiber (raw.map (cyl A).hom) t → pathWeight.obj j.2 × Fiber (raw.map A.hom) t :=
    fun z => ⟨z.val.1,⟨z.val.2,z.2⟩⟩
  apply small_of_injective (f := pack)
  intro a b e
  have q := congrArg Prod.fst e
  have r := congrArg (fun z => z.2.val) e
  exact Subtype.ext (Prod.ext q r)

variable (f : A ⟶ X) (g : A ⟶ Y)

theorem raw_small (ha : IsSmall A.hom) (hx : IsSmall X.hom) (hy : IsSmall Y.hom) :
    IsSmall (rawSum f g).hom :=
  small_glue (second_square f g) (small_glue (first_square f) (small_cyl ha) hx) hy

theorem bounded_sum (ha : HasCode A.hom) (hx : HasCode X.hom) (hy : HasCode Y.hom) :
    ∃ R : Replacement (rawSum f g), HasCode R.q.hom ∧
      ∀ x : Over B, trivialCofibrations _ ((act R.i).app x).left := by
  obtain ⟨a,fa⟩ := (recognized _).mp ha
  obtain ⟨x,fx⟩ := (recognized _).mp hx
  obtain ⟨y,fy⟩ := (recognized _).mp hy
  have h := raw_sharp f g (sharp A) (sharp X) (sharp Y)
  have s := raw_small f g a x y
  exact ⟨smallFactor _ s h,coded _ s h,stable _ h (sharp _)⟩

end HomotopyPushout
end RSTT.Triangulated
