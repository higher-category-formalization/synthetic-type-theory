import TriangulatedModel.CylinderTriples

/-!
# Dependent sections on the raw cylinder

A family of raw sections is exactly a pair of dependent branches
and a vertical path above the glue. We compute all three components
of restriction from the fibrant replacement.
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


open MonoidalCategory Section

variable (f : A ⟶ X) (g : A ⟶ Y) (R : CylinderCone (rawSum f g))
    (M : Over R.q.left) (K : Over B)

@[ext] structure Datum where
  l : K ⟶ atMap (inl f g R) M
  r : K ⟶ atMap (inr f g R) M
  track : weight ⊗ pullback K.hom A.hom ⟶ M.left
  over : track ≫ M.hom = weight ◁ second K A ≫ pathMap f g R
  source : endPoint false _ ≫ track = sub K f ≫ read _ _ l
  target : endPoint true _ ≫ track = sub K g ≫ read _ _ r

def separate (s : K ⟶ atMap R.i M) : Datum f g R M K where
  l := write _ _ (sub K (left f g) ≫ read _ _ s) (by
    rw [Category.assoc,read_over,← Category.assoc,act_second,Category.assoc]
    rfl)
  r := write _ _ (sub K (right f g) ≫ read _ _ s) (by
    rw [Category.assoc,read_over,← Category.assoc,act_second,Category.assoc]
    rfl)
  track := tube f g K ≫ read _ _ s
  over := by
    rw [Category.assoc,read_over,← Category.assoc,tube_second,Category.assoc]
    rfl
  source := by rw [← Category.assoc,tube_start,Category.assoc,read_write]
  target := by rw [← Category.assoc,tube_finish,Category.assoc,read_write]

theorem injective : Function.Injective (separate f g R M K) := by
  intro s t e
  have l := congrArg (fun d => read _ _ d.l) e
  have r := congrArg (fun d => read _ _ d.r) e
  dsimp only [separate] at l r
  rw [read_write,read_write] at l r
  exact read_ext _ _ (triples_ext f g K l r (congrArg Datum.track e))

theorem surjective : Function.Surjective (separate f g R M K) := by
  intro d
  obtain ⟨m,l,r,h⟩ := triples f g K (read _ _ d.l) (read _ _ d.r) d.track d.source d.target
  have e : m ≫ M.hom = second K (rawSum f g) ≫ R.i.left := by
    apply triples_ext f g K
    · rw [← Category.assoc,l,read_over,← Category.assoc,act_second,Category.assoc]
      rfl
    · rw [← Category.assoc,r,read_over,← Category.assoc,act_second,Category.assoc]
      rfl
    · rw [← Category.assoc,h,d.over,← Category.assoc,tube_second,Category.assoc]
      rfl
  refine ⟨write R.i M m e,?_⟩
  apply Datum.ext
  · apply read_ext
    dsimp only [separate]
    rw [read_write,read_write,l]
  · apply read_ext
    dsimp only [separate]
    rw [read_write,read_write,r]
  · dsimp only [separate]
    rw [read_write,h]

def presentation : (K ⟶ atMap R.i M) ≃ Datum f g R M K :=
  Equiv.ofBijective _ ⟨injective f g R M K,surjective f g R M K⟩

variable (h : K ⟶ allSections M)

def restrictData := separate f g R M K (h ≫ restrict R.i M)

theorem restrict_left :
    (restrictData f g R M K h).l = h ≫ restrict (inl f g R) M := by
  apply read_ext
  dsimp only [restrictData,separate]
  rw [read_write,read_restrict,read_restrict,← Category.assoc,← sub_comp]

theorem restrict_right :
    (restrictData f g R M K h).r = h ≫ restrict (inr f g R) M := by
  apply read_ext
  dsimp only [restrictData,separate]
  rw [read_write,read_restrict,read_restrict,← Category.assoc,← sub_comp]

theorem restrict_track :
    (restrictData f g R M K h).track =
      (unfoldCyl K A).hom ≫ sub K (joint f g ≫ R.i) ≫ run M h := by
  dsimp only [restrictData,separate]
  rw [read_restrict,tube,Category.assoc,sub_comp K (joint f g) R.i,Category.assoc]

end HomotopyPushout
end RSTT.Triangulated
