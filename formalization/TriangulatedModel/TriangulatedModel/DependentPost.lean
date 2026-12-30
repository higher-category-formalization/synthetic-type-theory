import TriangulatedModel.AcyclicRestriction

/-!
# Functoriality and homotopy invariance of dependent products

Apply the morphism between the motives to each value of the
dependent section. The result preserves trivial fibrations along
any map and equivalences between fibrant motives.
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


namespace HomotopyPushout.Section
open Universe Universe.Split
variable {B : Cubes.{u}} (A : Over B) {X Y Z : Over A.left}


variable (i : X ⟶ Y) (j : Y ⟶ Z)

def post : allSections (X := A) X ⟶ allSections (X := A) Y :=
  lift Y (run X (𝟙 _) ≫ i.left) (by rw [Category.assoc,Over.w,run_over])

theorem run_post {K : Over B} (h : K ⟶ allSections (X := A) X) :
    run Y (h ≫ post A i) = run X h ≫ i.left := by
  rw [run_natural,post,run_lift,← Category.assoc,← run_natural,Category.comp_id]

theorem post_comp : post A i ≫ post A j = post A (i ≫ j) := by
  apply run_ext
  rw [run_post,post,run_lift,post,run_lift,Category.assoc]
  rfl

theorem post_id : post A (𝟙 X) = 𝟙 _ := by
  apply run_ext
  rw [post,run_lift]
  exact Category.comp_id _

theorem post_trivial (hi : trivialFibrations _ i.left) :
    trivialFibrations _ (post A i).left := by
  rw [← cofibrations_rlp]
  intro U V k hk
  constructor
  intro a b sq
  let v := b ≫ (allSections (X := A) Y).hom
  let l : Over.mk (k ≫ v) ⟶ Over.mk v := Over.homMk k rfl
  have : Mono l.left := (cof_iff k).mp ((cofibration_iff _).mpr hk)
  let m : Over.mk (k ≫ v) ⟶ allSections (X := A) X := Over.homMk a (by
    rw [← Over.w (post A i),← Category.assoc a,sq.w,Category.assoc]
    rfl)
  let n : Over.mk v ⟶ allSections (X := A) Y := Over.homMk b rfl
  have e : m ≫ post A i = l ≫ n := Over.OverMorphism.ext sq.w
  have w := congrArg (run Y) e
  rw [run_post,run_natural] at w
  have : Cofibration (changeBase l A) := (cof_iff _).mpr (change_square l A).mono_snd_of_mono
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp hi
  have t : CommSq (run X m) (changeBase l A) i.left (run Y n) := ⟨w⟩
  let h : Over.mk v ⟶ allSections (X := A) X := lift X t.lift (by
    rw [← Over.w i,← Category.assoc,t.fac_right,run_over])
  have s : l ≫ h = m := by
    apply run_ext
    unfold h
    rw [run_natural,run_lift,t.fac_left]
  have r : h ≫ post A i = n := by
    apply run_ext
    unfold h
    rw [run_post,run_lift,t.fac_right]
  exact CommSq.HasLift.mk' ⟨h.left,congrArg (fun u => Over.Hom.left u) s,
    congrArg (fun u => Over.Hom.left u) r⟩

theorem post_weak [Fibration X.hom] [Fibration Y.hom] [WeakEquivalence i.left] :
    WeakEquivalence (post A i).left := by
  let g := pullback.lift (𝟙 X.left) i.left
    (show 𝟙 _ ≫ X.hom = i.left ≫ Y.hom by rw [Category.id_comp,Over.w])
  let F := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) g
  let Z := Over.mk (F.p ≫ pullback.fst X.hom Y.hom ≫ X.hom)
  let a : Z ⟶ X := Over.homMk (F.p ≫ pullback.fst _ _) (Category.assoc _ _ _)
  let b : Z ⟶ Y := Over.homMk (F.p ≫ pullback.snd _ _) (by
    rw [Category.assoc,← pullback.condition];rfl)
  let c : X ⟶ Z := Over.homMk F.i (by
    change F.i ≫ F.p ≫ pullback.fst X.hom Y.hom ≫ X.hom = X.hom
    rw [← Category.assoc,F.fac,← Category.assoc]
    exact (congrArg (· ≫ X.hom) (pullback.lift_fst _ _ _)).trans (Category.id_comp _))
  have u : c ≫ a = 𝟙 X := by
    apply Over.OverMorphism.ext
    change F.i ≫ F.p ≫ pullback.fst X.hom Y.hom = 𝟙 _
    rw [← Category.assoc,F.fac]
    exact pullback.lift_fst _ _ _
  have w : c ≫ b = i := by
    apply Over.OverMorphism.ext
    change F.i ≫ F.p ≫ pullback.snd X.hom Y.hom = i.left
    rw [← Category.assoc,F.fac]
    exact pullback.lift_snd _ _ _
  have : Fibration F.p := (fibration_iff _).mpr F.hp
  have : WeakEquivalence c.left := (weakEquivalence_iff _).mpr F.hi.2
  have : Fibration (pullback.fst X.hom Y.hom) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _).flip (mem_fibrations _))
  have : Fibration (pullback.snd X.hom Y.hom) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  have : Fibration a.left := inferInstanceAs (Fibration (F.p ≫ pullback.fst X.hom Y.hom))
  have : Fibration b.left := inferInstanceAs (Fibration (F.p ≫ pullback.snd X.hom Y.hom))
  have : WeakEquivalence a.left := weakEquivalence_of_precomp_of_fac
    (show c.left ≫ a.left = 𝟙 _ from congrArg (fun k => Over.Hom.left k) u)
  have : WeakEquivalence b.left := weakEquivalence_of_precomp_of_fac
    (show c.left ≫ b.left = i.left from congrArg (fun k => Over.Hom.left k) w)
  have := ((mem_trivialFibrations_iff _).mp (post_trivial A a (mem_trivialFibrations _))).2
  have := ((mem_trivialFibrations_iff _).mp (post_trivial A b (mem_trivialFibrations _))).2
  have y : post A c ≫ post A a = 𝟙 _ := by rw [post_comp,u,post_id]
  have : WeakEquivalence (post A c).left := weakEquivalence_of_postcomp_of_fac
    (show (post A c).left ≫ (post A a).left = 𝟙 _ from congrArg (fun k => Over.Hom.left k) y)
  rw [← w,← post_comp]
  exact inferInstanceAs (WeakEquivalence ((post A c).left ≫ (post A b).left))

end HomotopyPushout.Section
end RSTT.Triangulated
