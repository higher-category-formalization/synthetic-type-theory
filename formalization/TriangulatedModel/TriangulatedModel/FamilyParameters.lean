import TriangulatedModel.FamilyPullback

/-!
# The universal relative comparability test

Extend a section with arbitrary parameters K → L. Its projection
to B can vary over the entire context and with all parameters.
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

abbrev parametersOf (B : Cubes.{u}) := B ⊗ squareBase
abbrev base (B : Cubes.{u}) := fst B squareBase
abbrev regionOf (B : Cubes.{u}) := reindex regionMap (snd B squareBase)
abbrev source := reindex p (base B)
abbrev sections := Universe.Split.maps (regionOf B) (source p)
abbrev comparison := const (regionOf B) (source p)

theorem mono : Mono (regionOf B).hom :=
  (IsPullback.of_hasPullback (snd B squareBase) regionMap).flip.mono_snd_of_mono

theorem iso : IsIso (restrict.map (regionOf B).hom) := by
  have := mono (B := B)
  exact covers_iso (pulled (IsPullback.of_hasPullback (snd B squareBase) regionMap).flip)

theorem source_fib [Fibration p] : Fibration (source p).hom :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback _ p).flip (mem_fibrations p))

theorem region_fib : Fibration (regionOf B).hom :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback _ regionMap).flip ((fibration_iff _).mp Simplicial.region_fib))

theorem comparison_fib [Fibration p] : Fibration (comparison p).left := by
  have := mono (B := B)
  have := source_fib p
  have := region_fib (B := B)
  exact constant_fib _ _

theorem trivial_of_local [Fibration p] (h : Reflect.Local p) :
    trivialFibrations _ (comparison p).left := by
  have := mono (B := B)
  have := iso (B := B)
  have := source_fib p
  exact trivial _ _ (Reflect.pull (IsPullback.of_hasPullback _ _).flip h)

variable {k : U ⟶ V} [Mono k] {i j : V ⟶ interval}

theorem tensor_extend (h : trivialFibrations _ (comparison p).left)
    (c : Covers k i j) {K L : Cubes.{u}} (v : K ⟶ L) [Mono v]
    (a : V ⊗ K ⟶ X) (b : U ⊗ L ⟶ X) (d : V ⊗ L ⟶ B)
    (ha : a ≫ p = V ◁ v ≫ d) (hb : b ≫ p = k ▷ L ≫ d)
    (w : k ▷ K ≫ a = U ◁ v ≫ b) :
    ∃ g : V ⊗ L ⟶ X, V ◁ v ≫ g = a ∧ k ▷ L ≫ g = b ∧ g ≫ p = d := by
  let y : Over (parametersOf B) := Over.mk (lift d (fst V L ≫ lift i j))
  let x : Over (parametersOf B) := Over.mk (V ◁ v ≫ y.hom)
  let z : x ⟶ y := Over.homMk (V ◁ v) rfl
  have mz : Mono z.left := (cof_iff _).mp ((cofibration_iff _).mpr
    ((hom_quillen V).map_cofibration v ((cofibration_iff _).mp ((cof_iff _).mpr inferInstance))))
  have rel := of_rlp (regionOf B) (source p) z
    (MorphismProperty.hasLiftingProperty_of_wfs _ _ ((cofibration_iff _).mp
      ((cof_iff _).mpr mz)) h)
  have sq : IsPullback (k ▷ K) (U ◁ v) z.left (k ▷ L) := by
    refine IsPullback.of_bot ?_ (whisker_exchange k v).symm (Test.product_square k L)
    change IsPullback _ (U ◁ v ≫ _) (V ◁ v ≫ _) _
    rw [whiskerLeft_fst,whiskerLeft_fst]
    exact Test.product_square k K
  let t := IsPullback.of_hasPullback (snd B squareBase) regionMap
  have e : y.hom ≫ snd B squareBase = fst V L ≫ lift i j := lift_snd _ _
  let u := (Test.product_square k L).paste_vert (presentation c).flip
  let l := t.lift (k ▷ L ≫ y.hom) (fst U L ≫ name c) (by rw [Category.assoc,e]; exact u.w)
  have pb : IsPullback (k ▷ L) l y.hom (regionOf B).hom := by
    refine IsPullback.of_bot ?_ (t.lift_fst _ _ _).symm t
    rw [e,show l ≫ pullback.snd _ _ = _ from t.lift_snd _ _ _]
    exact u
  have g : y.hom ≫ base B = d := lift_fst _ _
  exact apply_ext (regionOf B) z p (base B) rel pb sq a b
    (ha.trans ((congrArg (z.left ≫ ·) g.symm).trans (Category.assoc _ _ _).symm))
    (by rw [g];exact hb) w |>.imp fun _ e => ⟨e.1,e.2.1,e.2.2.trans g⟩

end Simplicial.Family
end RSTT.Triangulated
