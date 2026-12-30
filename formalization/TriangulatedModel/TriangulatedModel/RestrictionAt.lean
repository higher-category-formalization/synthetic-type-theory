import TriangulatedModel.CylinderChange

/-!
# Restriction over a specified parameter

For a variable gluing map the comparison with the raw cylinder
need not be an equivalence everywhere. We only require it to be
acyclic after substitutions which factor through the chosen point.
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


namespace Section

variable (i : A ⟶ X) (M : Over X.left) [Fibration M.hom]

theorem extend_at {K L : Over B} (j : K ⟶ L) [Mono j.left]
    (hk : trivialCofibrations _ (sub K i)) (hl : trivialCofibrations _ (sub L i))
    (m : K ⟶ allSections M) (n : L ⟶ atMap i M)
    (e : m ≫ restrict i M = j ≫ n) :
    ∃ z : L ⟶ allSections M, j ≫ z = m ∧ z ≫ restrict i M = n := by
  have u := congrArg (read i M) e
  rw [read_restrict,read_natural] at u
  have : Mono (changeBase j X) := (change_square j X).mono_snd_of_mono
  have : Mono ((act i).app L).left :=
    (cof_iff _).mp ((mem_trivialCofibrations_iff _).mp hl).1
  obtain ⟨z,l,r,w⟩ := Universe.Split.glue (intersection i j) hk hl M.hom
    (run M m) (read i M n) (second L X)
    ((run_over _ _).trans (change_second j X).symm)
    ((read_over _ _ _).trans (act_second i L).symm) u
  refine ⟨lift M z w,run_ext M ?_,read_ext i M ?_⟩
  · rw [run_natural,run_lift,l]
  · rw [read_restrict,run_lift,r]

theorem restrict_at (T : Over B)
    (h : ∀ (K : Over B) (_ : K ⟶ T), trivialCofibrations _ (sub K i)) :
    trivialFibrations _ (sub T (restrict i M)) := by
  rw [← cofibrations_rlp]
  intro U V j hj
  constructor
  intro a b sq
  let x := b ≫ first T (atMap i M)
  let t : Over.mk (x ≫ T.hom) ⟶ T := Over.homMk x rfl
  let L := Over.mk (x ≫ T.hom)
  let K := Over.mk (j ≫ L.hom)
  let k : K ⟶ L := Over.homMk j rfl
  have : Mono k.left := (cof_iff j).mp ((cofibration_iff _).mpr hj)
  have u : a ≫ first T (allSections M) = j ≫ x := by
    unfold x
    rw [← Category.assoc,← sq.w,Category.assoc,act_first]
  let n : L ⟶ atMap i M := Over.homMk (b ≫ second T (atMap i M)) (by
    change _ = (b ≫ first T _) ≫ _
    rw [Category.assoc,← pullback.condition,Category.assoc])
  let m : K ⟶ allSections M := Over.homMk (a ≫ second T (allSections M)) (by
    change _ = j ≫ x ≫ T.hom
    rw [Category.assoc,← pullback.condition,← Category.assoc,u,Category.assoc])
  have e : m ≫ restrict i M = k ≫ n := by
    apply Over.OverMorphism.ext
    change (a ≫ second T _) ≫ (restrict i M).left = j ≫ b ≫ second T _
    rw [Category.assoc,← act_second,← Category.assoc,sq.w,Category.assoc]
  obtain ⟨z,l,r⟩ := extend_at i M k (h K (k ≫ t)) (h L t) m n e
  have s : x ≫ T.hom = z.left ≫ (allSections M).hom := (Over.w z).symm
  let v := pullback.lift x z.left s
  have w : v ≫ first T (allSections M) = x := pullback.lift_fst _ _ _
  have p : v ≫ second T (allSections M) = z.left := pullback.lift_snd _ _ _
  refine CommSq.HasLift.mk' ⟨v,?_,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc,w,u]
    · rw [Category.assoc,p]
      exact congrArg (fun t => Over.Hom.left t) l
  · apply pullback.hom_ext
    · rw [Category.assoc,act_first,w]
    · rw [Category.assoc,act_second,← Category.assoc,p]
      exact congrArg (fun t => Over.Hom.left t) r

end Section
end HomotopyPushout
end RSTT.Triangulated
