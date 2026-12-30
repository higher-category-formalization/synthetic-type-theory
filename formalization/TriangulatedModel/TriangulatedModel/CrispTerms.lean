import TriangulatedModel.Crisp

/-!
# The slice counit and mapping types in the same universe

The slice adjunction acts on maps by taking interval powers and
composing with its counit. Its representing type and both mapping
types stay small over arbitrary crisp parameters.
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

namespace Crisp
open Universe.Split
variable {K : SSet.{u}} (n : ℕ)

variable (D A : Fam K)

abbrev ε : (P n).obj ((R n).obj A) ⟶ A := (tiny n).counit.app A

def action {X : Over K} (g : (product D).obj (base.obj X) ⟶ (R n).obj A) :
    (product ((P n).obj D)).obj (base.obj X) ⟶ A :=
  (commuteBase n D).inv.app X ≫ (P n).map g ≫ ε n A

theorem computes {X : Over K} (g : (product D).obj (base.obj X) ⟶ (R n).obj A) :
    (parameters D).homEquiv X _ g ≫ (transpose n D).hom.app A =
      (parameters ((P n).obj D)).homEquiv X A (action n D A g) := by
  let L := ((parameters D).comp (tiny n)).ofNatIsoLeft (commuteBase n D)
  have e : (L.homEquiv X A).symm ((parameters D).homEquiv X _ g) = action n D A g := by
    unfold L action
    rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply,Adjunction.comp_homEquiv]
    rw [Equiv.symm_trans_apply]
    exact congrArg ((commuteBase n D).inv.app X ≫ ·)
      ((congrArg ((tiny n).homEquiv _ _).symm
        (((parameters D).homEquiv X _).symm_apply_apply g)).trans
        ((tiny n).homEquiv_counit _ _ g))
  refine Eq.trans ?_ (congrArg ((parameters ((P n).obj D)).homEquiv X A) e)
  have w := compare_right L (parameters ((P n).obj D))
    ((L.homEquiv X A).symm ((parameters D).homEquiv X _ g))
  rw [Equiv.apply_symm_apply] at w
  exact w

open MonoidalCategory

theorem interval_fib {X Y : Cubes.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration (TinyInterval.Derived.power.map p) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro M N i hi
  apply (cylinder.hasLiftingProperty_iff i p).mp
  refine MorphismProperty.hasLiftingProperty_of_wfs _ _
    (show trivialCofibrations _ ((tensorRight interval).map i) from ?_) (mem_fibrations p)
  change cofibrations _ _ ∧ weakEquivalences _ _
  change cofibrations _ _ ∧ weakEquivalences _ _ at hi
  rw [(classes _).cof,(classes _).weak] at hi ⊢
  have w (P : Shapeᵒᵖ) :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mp
      (((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mpr
        ⟨hi.1 P,hi.2 P⟩).whiskerRight (interval.obj P))
  exact ⟨fun P => (w P).1,fun P => (w P).2⟩

theorem P_fib [h : Fibration D.hom] : Fibration ((P n).obj D).hom := by
  induction n generalizing D with
  | zero => exact h
  | succ n ih =>
    let Z : Fam K := (P 1).obj D
    have : Fibration Z.hom := interval_fib D.hom
    exact ih Z

theorem maps_fib [Fibration D.hom] [Fibration A.hom] : Fibration (maps D A).hom := by
  have : Fibration (pullback.snd A.hom D.hom) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback _ _) (mem_fibrations A.hom))
  exact Products.fibration D.hom (pullback.snd A.hom D.hom)

section Small

variable {J : SSet.{u+1}} (B C : Fam J)

theorem P_code (h : Universe.HasCode B.hom) : Universe.HasCode ((P n).obj B).hom := by
  obtain ⟨s,t⟩ := (Universe.recognized _).mp h
  refine (Universe.recognized _).mpr ⟨?_,P_fib n B⟩
  intro I y
  exact s (⟨(extendN n).op.obj I.1,I.2⟩) y

theorem R_code (h : Universe.HasCode B.hom) : Universe.HasCode ((R n).obj B).hom :=
  Transpose.dependent n (B := constant.obj J) B.hom h

theorem maps_code (h : Universe.HasCode B.hom) (k : Universe.HasCode C.hom) :
    Universe.HasCode (maps B C).hom := by
  obtain ⟨s,t⟩ := (Universe.recognized _).mp h
  obtain ⟨s',t'⟩ := (Universe.recognized _).mp k
  exact (Universe.recognized _).mpr
    ⟨Universe.small_pi s (Universe.small_pullback (IsPullback.of_hasPullback _ _) s'),maps_fib B C⟩

end Small
end Crisp
end RSTT.Triangulated
