import TriangulatedModel.RelativeMapping

/-!
# Transfer and detection along covers

Weak equivalences of fibrations over a fixed base preserve the
relative test. Its restriction for a reflected family is already
an isomorphism. A mono on which the two relative tests succeed
propagates equivalence from the smaller mapping space to the larger.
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

namespace Simplicial.Relative
open MonoidalCategory MonoidalClosed
variable {X Y B U V : Cubes.{u}} (k : U ⟶ V) (p : X ⟶ B)

variable {p} {q : Y ⟶ B} {f : X ⟶ Y} (w : f ≫ q = p)

def change (w : f ≫ q = p) : target k p ⟶ target k q :=
  pullback.lift (first k p ≫ (mapping U).map f) (second k p)
    (by rw [Category.assoc,← Functor.map_comp,w]; exact pullback.condition)

theorem change_first (w : f ≫ q = p) :
    change k w ≫ first k q = first k p ≫ (mapping U).map f := pullback.lift_fst _ _ _

theorem change_second (w : f ≫ q = p) :
    change k w ≫ second k q = second k p := pullback.lift_snd _ _ _

theorem natural (w : f ≫ q = p) :
    test k p ≫ change k w = (mapping V).map f ≫ test k q := by
  apply pullback.hom_ext
  · change _ ≫ first k q = _ ≫ first k q
    rw [Category.assoc,change_first,← Category.assoc,test_first,Category.assoc,test_first]
    exact square k f
  · change _ ≫ second k q = _ ≫ second k q
    rw [Category.assoc,change_second,test_second,Category.assoc,test_second,
      ← Functor.map_comp,w]

variable [Fibration p] [Fibration q]

include w in
theorem change_weak (h : WeakEquivalence ((mapping U).map f)) :
    WeakEquivalence (change k w) := by
  have := mapping_fibration U p
  have := mapping_fibration U q
  exact Universe.Split.weak_after_base_change (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) ((Functor.map_comp _ _ _).symm.trans
      (congrArg (mapping U).map w)) (change_first k w) (change_second k w)

include w in
theorem transfer [WeakEquivalence f] (h : WeakEquivalence (test k q)) :
    WeakEquivalence (test k p) := by
  have := change_weak k w (map_weak w U)
  have := map_weak w V
  exact weakEquivalence_of_postcomp_of_fac (natural k w)

include w in
theorem from_cover (h : WeakEquivalence ((mapping U).map f))
    (a : WeakEquivalence (test k p)) (b : WeakEquivalence (test k q)) :
    WeakEquivalence ((mapping V).map f) := by
  have := change_weak k w h
  exact weakEquivalence_of_postcomp_of_fac (natural k w).symm

variable (p)

omit [Fibration p] in
theorem reflected [IsIso (restrict.map k)] :
    IsIso (test k (Reflect.family p).hom) := by
  have iso (Z : Cubes.{u}) : IsIso (along k (Reflect.L.obj Z)) := by
    have := pre_iso k (restrict.obj Z)
    exact point.map_isIso ((pre k).app (embed.obj (restrict.obj Z)))
  have lift (Z : Cubes.{u}) := (parameters Z).isRightAdjoint
  have a := (Reflect.square p).map (mapping U)
  have b := (Reflect.square p).map (mapping V)
  have c : IsPullback (along k (Reflect.L.obj X)) ((mapping V).map (Reflect.L.map p))
      ((mapping U).map (Reflect.L.map p)) (along k (Reflect.L.obj B)) :=
    IsPullback.of_horiz_isIso ⟨square _ _⟩
  have d : IsPullback (along k (Reflect.family p).left)
      ((mapping V).map (Reflect.family p).hom) ((mapping U).map (Reflect.family p).hom)
      (along k B) := by
    refine IsPullback.of_right ?_ (square _ _) a
    rw [square,square]
    exact b.paste_horiz c
  exact inferInstanceAs (IsIso d.isoPullback.hom)

end Simplicial.Relative
end RSTT.Triangulated
