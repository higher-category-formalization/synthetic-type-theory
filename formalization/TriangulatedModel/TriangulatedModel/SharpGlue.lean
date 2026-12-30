import TriangulatedModel.SharpSmall

/-!
# Gluing acyclic cofibrations along a cartesian face

The left leg is a mono. After lifting the right piece, the common
boundary and the original left piece form a union inside the new
left piece. A relative lift across that union solves the problem.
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
variable {B : Cubes.{u}} {A X Y Z : Over B}

section
variable {U L R T U' L' R' T' : Cubes.{u}}
    {a : U ⟶ L} {b : U ⟶ R} {c : L ⟶ T} {d : R ⟶ T}
    {a' : U' ⟶ L'} {b' : U' ⟶ R'} {c' : L' ⟶ T'} {d' : R' ⟶ T'}
    {i : U ⟶ U'} {j : L ⟶ L'} {k : R ⟶ R'} {m : T ⟶ T'}

theorem glue_cube (top : IsPushout a b c d) (bot : IsPushout a' b' c' d')
    [Mono a'] (left : IsPullback i a a' j) (right : i ≫ b' = b ≫ k)
    (l : j ≫ c' = c ≫ m) (r : k ≫ d' = d ≫ m)
    (hi : trivialCofibrations _ i) (hj : trivialCofibrations _ j)
    (hk : trivialCofibrations _ k) : trivialCofibrations _ m := by
  have := (cof_iff j).mp ((cofibration_iff _).mpr hj.1)
  rw [← fibrations_llp]
  intro E D p hp
  have := (fibration_iff p).mpr hp
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ hk hp
  constructor
  intro x y sq
  have t : CommSq (d ≫ x) k p (d' ≫ y) :=
    ⟨by rw [Category.assoc,sq.w,← Category.assoc,← r,Category.assoc]⟩
  obtain ⟨z,u,v,w⟩ := Universe.Split.glue left hi hj p (b' ≫ t.lift) (c ≫ x) (c' ≫ y)
    (by rw [Category.assoc,t.fac_right,← Category.assoc,← bot.w,Category.assoc])
    (by rw [Category.assoc,sq.w,← Category.assoc,← l,Category.assoc])
    (by rw [← Category.assoc,right,Category.assoc,t.fac_left,← Category.assoc,
      ← top.w,Category.assoc])
  refine CommSq.HasLift.mk' ⟨bot.desc z t.lift u,?_,?_⟩
  · apply top.hom_ext
    · rw [← Category.assoc,← l,Category.assoc,bot.inl_desc,v]
    · rw [← Category.assoc,← r,Category.assoc,bot.inr_desc,t.fac_left]
  · apply bot.hom_ext
    · rw [← Category.assoc,bot.inl_desc,w]
    · rw [← Category.assoc,bot.inr_desc,t.fac_right]

end

abbrev atBase (X : Over B) := product X ⋙ Over.forget B

theorem pulled {a : A ⟶ X} {b : A ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (s : IsPushout a b c d) (K : Over B) :
    IsPushout ((atBase K).map a) ((atBase K).map b)
      ((atBase K).map c) ((atBase K).map d) := by
  have := (adj K).isLeftAdjoint
  exact (atBase K).map_isPushout s

theorem natural {K H : Over B} (i : K ⟶ H) (f : A ⟶ X) :
    ((act i).app A).left ≫ (atBase H).map f =
      (atBase K).map f ≫ ((act i).app X).left :=
  congrArg (fun t => Over.Hom.left t) ((act i).naturality f).symm

theorem acyclic (h : Sharp A) (i : X ⟶ Y) (w : trivialCofibrations _ i.left) :
    trivialCofibrations _ ((act i).app A).left := by
  have := (cof_iff i.left).mp ((cofibration_iff _).mpr w.1)
  exact (mem_trivialCofibrations_iff _).mpr
    ⟨(cof_iff _).mpr (act_square i A).mono_snd_of_mono,h i w⟩

theorem glue {a : A ⟶ X} {b : A ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (s : IsPushout a b c d) [Mono a.left]
    (ha : Sharp A) (hx : Sharp X) (hy : Sharp Y) : Sharp Z := by
  intro K H i w
  have : Mono ((atBase H).map a) := (change_square a H).mono_snd_of_mono
  exact ((mem_trivialCofibrations_iff _).mp
    (glue_cube (pulled s K) (pulled s H) (intersection i a)
      (natural i b) (natural i c) (natural i d)
      (acyclic ha i w) (acyclic hx i w) (acyclic hy i w))).2

end HomotopyPushout
end RSTT.Triangulated
