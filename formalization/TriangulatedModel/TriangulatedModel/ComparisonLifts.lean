import TriangulatedModel.SliceRestriction

/-!
# The internal restriction is a trivial fibration for simplicial types

A monosquare of contexts gives a union of two subobjects. The
induced restriction from the whole context is a trivial fibration
of mapping spaces by a pullback and two out of three.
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


open MonoidalCategory MonoidalClosed

namespace Simplicial.Test
open Universe.Split

variable {A B C D X : Cubes.{u}}

theorem along_comp (i : A ⟶ B) (j : B ⟶ C) :
    along (i ≫ j) X = along j X ≫ along i X := by
  rw [along,pre_map]
  rfl

theorem family_pre (i : A ⟶ B) {K : SSet.{u}} (f : B ⊗ constant.obj K ⟶ X) :
    family B X K f ≫ along i X = family A X K (i ▷ _ ≫ f) := by
  change constantPoint.homEquiv _ _ (curry f) ≫ point.map _ =
    constantPoint.homEquiv _ _ (curry _)
  rw [← constantPoint.homEquiv_naturality_right,curry_pre_app]

theorem extend (i : A ⟶ B) [Mono i] [IsFibrant X]
    (w : WeakEquivalence (along i X)) (f : A ⟶ X) : ∃ g : B ⟶ X, i ≫ g = f := by
  have := along_fibration i X
  have : Cofibration (initial.to (𝟙_ SSet.{u})) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).mpr inferInstance
  have sq : CommSq (initial.to _) (initial.to _) (along i X) (vertex f) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let b := (family B X _).symm sq.lift
  have e : i ▷ constant.obj (𝟙_ SSet.{u}) ≫ b = (ρ_ A).hom ≫ f := by
    apply (family A X _).injective
    rw [← family_pre]
    unfold b
    rw [Equiv.apply_symm_apply]
    exact sq.fac_right
  refine ⟨(ρ_ B).inv ≫ b, ?_⟩
  rw [← Category.assoc, rightUnitor_inv_naturality,Category.assoc]
  exact (congrArg ((ρ_ A).inv ≫ ·) e).trans (Iso.inv_hom_id_assoc _ _)

variable (X) [IsFibrant X]

theorem relative (hx : IsSimp X) {x y : Over squareBase.{u}} (j : x ⟶ y) [Mono j.left] :
    Relative regionMap X j := by
  intro a b e
  let p := Over.mk regionMap.{u}
  let s := change_square j p
  let po := IsPushout.of_hasPushout (first x p) (changeBase j p)
  let i := po.desc j.left (first y p) s.w
  have c (z : Over squareBase.{u}) := pulled (IsPullback.of_hasPullback z.hom regionMap).flip
  have m (z : Over squareBase.{u}) : Mono (first z p) := by
    unfold first p
    exact (IsPullback.of_hasPullback _ regionMap).flip.mono_snd_of_mono
  have : Mono i := po.desc_mono_of_isPullback s
  have ht : trivialFibrations _ (along (first x p) X) :=
    (mem_trivialFibrations_iff _).mpr ⟨along_fibration _ _,hx _ _ _ (c x)⟩
  have hw := (trivialFibrations _).of_isPullback (pull po X) ht
  have : WeakEquivalence (along (pushout.inr (first x p) (changeBase j p)) X) :=
    (mem_trivialFibrations_iff _).mp hw |>.2
  have w : WeakEquivalence (along i X) := by
    rw [← weakEquivalence_postcomp_iff _ (along (pushout.inr (first x p) (changeBase j p)) X),
      ← along_comp]
    unfold i
    rw [po.inr_desc]
    exact hx _ _ _ (c y)
  obtain ⟨g,t⟩ := extend i w (po.desc a b e)
  refine ⟨g,?_,?_⟩
  · rw [← po.inl_desc _ _ s.w,Category.assoc,t,po.inl_desc]
  · rw [← po.inr_desc _ _ s.w,Category.assoc,t,po.inr_desc]

theorem trivial (hx : IsSimp X) : trivialFibrations _ (test regionMap X).left := by
  rw [← cofibrations_rlp]
  intro A B j hj
  have := (cof_iff _).mp ((cofibration_iff _).mpr hj)
  apply rlp_of_relative
  intro x
  exact relative X hx _

theorem fibration {p : D ⟶ B} [Mono p] [Fibration p] :
    Fibration (test p X).left := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro C A i hi
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp hi
  have := (cof_iff _).mp c
  apply rlp_of_relative
  intro f a b e
  let j : Over.mk (i ≫ f) ⟶ Over.mk f := Over.homMk i rfl
  have sq := (change_square j (Over.mk p)).flip
  have : Mono (first (Over.mk f) (Over.mk p)) :=
    (IsPullback.of_hasPullback f p).flip.mono_snd_of_mono
  have : Mono j.left := inferInstanceAs (Mono i)
  have : Mono (changeBase j (Over.mk p)) := sq.mono_fst_of_mono
  have : WeakEquivalence (changeBase j (Over.mk p)) :=
    Products.arg_weak p (x := f) (i := i) rfl
  obtain ⟨g,l,r,_⟩ := Universe.Split.glue sq ((mem_trivialCofibrations_iff _).mpr
    ⟨(cof_iff _).mpr inferInstance,inferInstance⟩) hi (terminal.from X) b a (terminal.from _)
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _) e.symm
  exact ⟨g,r,l⟩

end Simplicial.Test
end RSTT.Triangulated
