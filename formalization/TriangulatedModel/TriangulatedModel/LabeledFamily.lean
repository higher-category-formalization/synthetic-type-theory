import TriangulatedModel.FamilyMap

/-!
# Families indexed by a map out of the evaluation context

Reindex the motive along a fixed label. The resulting composite of
a dependent sum and product represents a parameter and a section of
the labeled motive on every argument.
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


namespace HomotopyPushout.Family
open Universe Universe.Split
variable {B : Cubes.{u}} {A H K L : Over B}
variable {W : Cubes.{u}} (d : pullback H.hom A.hom ⟶ W) (Z : Over W)


abbrev atLabel := Over.mk (pullback.fst d Z.hom)
abbrev bundle := total (H := H) (A := A) (atLabel d Z)
abbrev base := parameter (H := H) (A := A) (atLabel d Z)

def read (m : K ⟶ bundle d Z) : pullback K.hom A.hom ⟶ Z.left :=
  value (atLabel d Z) m ≫ pullback.snd d Z.hom

theorem read_over (m : K ⟶ bundle d Z) :
    read d Z m ≫ Z.hom = changeBase (m ≫ base d Z) A ≫ d := by
  rw [read,Category.assoc,← pullback.condition,← Category.assoc]
  exact congrArg (· ≫ d) (over (atLabel d Z) m)

theorem read_natural (m : K ⟶ bundle d Z) (j : L ⟶ K) :
    read d Z (j ≫ m) = changeBase j A ≫ read d Z m := by
  rw [read,natural,Category.assoc,read]

theorem identify {m n : K ⟶ bundle d Z} (h : m ≫ base d Z = n ≫ base d Z)
    (e : read d Z m = read d Z n) : m = n := by
  apply ext _ h
  apply pullback.hom_ext _ e
  exact (over _ m).trans ((congrArg (fun t => changeBase t A) h).trans (over _ n).symm)

theorem produce (h : K ⟶ H) (u : pullback K.hom A.hom ⟶ Z.left)
    (e : u ≫ Z.hom = changeBase h A ≫ d) :
    ∃! m : K ⟶ bundle d Z, m ≫ base d Z = h ∧ read d Z m = u := by
  obtain ⟨m,⟨l,r⟩,_⟩ := unique (atLabel d Z) h (pullback.lift _ _ e.symm)
    (pullback.lift_fst _ _ _)
  have b : read d Z m = u := by rw [read,r,pullback.lift_snd]
  refine ⟨m,⟨l,b⟩,?_⟩
  rintro n ⟨t,w⟩
  exact identify d Z (t.trans l.symm) (w.trans b.symm)

variable {Z} {V : Over W} (i : Z ⟶ V)
abbrev pointwise : atLabel d Z ⟶ atLabel d V :=
  Over.homMk ((act i).app (Over.mk d)).left (act_first i _)

abbrev applyMap : bundle d Z ⟶ bundle d V := mapped (H := H) (A := A) (pointwise d i)

theorem applyMap_base : applyMap d i ≫ base d V = base d Z :=
  mapped_parameter (pointwise d i)

theorem applyMap_value (m : K ⟶ bundle d Z) :
    read d V (m ≫ applyMap d i) = read d Z m ≫ i.left := by
  have e : (pointwise d i).left ≫ pullback.snd d V.hom =
      pullback.snd d Z.hom ≫ i.left := act_second i _
  rw [read,read,applyMap,mapped_value,Category.assoc,e,Category.assoc]

theorem atLabel_fib [Fibration Z.hom] : Fibration (atLabel d Z).hom :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback d Z.hom).flip (mem_fibrations Z.hom))

theorem applyMap_weak [Fibration Z.hom] [Fibration V.hom] [WeakEquivalence i.left] :
    WeakEquivalence (applyMap d i).left := by
  have := atLabel_fib d (Z := Z)
  have := atLabel_fib d (Z := V)
  have : WeakEquivalence (pointwise d i).left := Fibers.total d i
  exact mapped_weak (pointwise d i)

theorem bundle_fib [Fibration H.hom] [Fibration A.hom] [Fibration Z.hom] :
    Fibration (bundle d Z).hom := by
  have := atLabel_fib d (Z := Z)
  exact fibration

end HomotopyPushout.Family
end RSTT.Triangulated
