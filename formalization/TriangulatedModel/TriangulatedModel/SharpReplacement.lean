import TriangulatedModel.SimplicialClosure

/-!
# Base change of an injective replacement

We need replacements that are acyclic under arbitrary substitutions.
The raw double mapping cylinder is generally not a fibration. Instead,
use preservation of trivial cofibrations by base change, then factor
an arbitrary substitution into a trivial cofibration and a fibration.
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

def Sharp (A : Over B) : Prop :=
  ∀ ⦃X Y : Over B⦄ (i : X ⟶ Y), trivialCofibrations Cubes i.left →
    WeakEquivalence ((act i).app A).left

theorem sharp (A : Over B) [Fibration A.hom] : Sharp A := by
  intro X Y i h
  have := ((mem_trivialCofibrations_iff _).mp h).2
  have : Fibration (second A Y) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  exact (isRightProper_iff _).mp proper (act_square i A) this inferInstance

theorem exchange (i : X ⟶ Y) (A : Over B) :
    changeBase i A ≫ (pullbackSymmetry Y.hom A.hom).hom =
      (pullbackSymmetry X.hom A.hom).hom ≫ ((act i).app A).left := by
  apply pullback.hom_ext
  · rw [Category.assoc,pullbackSymmetry_hom_comp_fst,Category.assoc]
    exact (change_second i A).trans
      (((congrArg ((pullbackSymmetry X.hom A.hom).hom ≫ ·) (act_first i A)).trans
        (pullbackSymmetry_hom_comp_fst _ _)).symm)
  · rw [Category.assoc,pullbackSymmetry_hom_comp_snd,Category.assoc]
    refine (change_first i A).trans (Eq.symm ?_)
    refine (congrArg ((pullbackSymmetry X.hom A.hom).hom ≫ ·) (act_second i A)).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ i.left) (pullbackSymmetry_hom_comp_snd _ _)

theorem Sharp.change (h : Sharp A) (i : X ⟶ Y) (w : trivialCofibrations Cubes i.left) :
    WeakEquivalence (changeBase i A) := by
  have := h i w
  exact weakEquivalence_of_postcomp_of_fac (exchange i A)

theorem in_fibration (i : X ⟶ Y) [WeakEquivalence i.left] (A : Over B) [Fibration A.hom] :
    WeakEquivalence ((act i).app A).left := by
  have : Fibration (second A Y) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  exact (isRightProper_iff _).mp proper (act_square i A) this inferInstance

theorem stable (i : X ⟶ Y) [Mono i.left] [WeakEquivalence i.left]
    (hx : Sharp X) (hy : Sharp Y) (A : Over B) :
    trivialCofibrations _ ((act i).app A).left := by
  rw [mem_trivialCofibrations_iff,cof_iff]
  refine ⟨(act_square i A).mono_snd_of_mono,?_⟩
  let R := replace A
  have h : trivialCofibrations _ R.i.left := (mem_trivialCofibrations_iff _).mpr
    ⟨(cof_iff _).mpr R.mono,R.weak⟩
  have := hx.change R.i h
  have := hy.change R.i h
  have := in_fibration i R.q
  have w : ((act i).app A).left ≫ changeBase R.i Y =
      changeBase R.i X ≫ ((act i).app R.q).left :=
    congrArg (fun m => Over.Hom.left m) ((act i).naturality R.i).symm
  exact weakEquivalence_of_postcomp_of_fac w

end HomotopyPushout
end RSTT.Triangulated
