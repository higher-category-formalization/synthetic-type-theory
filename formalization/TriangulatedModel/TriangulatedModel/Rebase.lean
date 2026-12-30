import TriangulatedModel.Split

/-!
# Change of base for relative weak equivalences

Factor the graph into a trivial cofibration followed by a fibration.
Both projections out of the intermediate object are trivial fibrations.
This argument works in each Kan–Quillen row. The relative weak
equivalence need not be an injective fibration.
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

namespace Universe.Split

section Brown
variable {C : Type*} [Category* C] [ModelCategory C]
    {B E D T X : C} {p : E ⟶ B} {q : D ⟶ B} {i : E ⟶ D}
    {s : T ⟶ E} {t : T ⟶ D} {f : X ⟶ B}

theorem weak_after_base_change
    {U V : C} {u : U ⟶ E} {v : V ⟶ D} {l : U ⟶ X} {r : V ⟶ X}
    (a : IsPullback u l p f) (b : IsPullback v r q f)
    [Fibration p] [Fibration q] [WeakEquivalence i]
    (w : i ≫ q = p) {k : U ⟶ V} (e : k ≫ v = u ≫ i) (e' : k ≫ r = l) :
    WeakEquivalence k := by
  let g := pullback.lift (𝟙 E) i (show 𝟙 E ≫ p = i ≫ q by rw [w, Category.id_comp])
  let F := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) g
  let m := F.p ≫ pullback.fst p q
  let n := F.p ≫ pullback.snd p q
  have hm : F.i ≫ m = 𝟙 _ := by
    unfold m
    rw [← Category.assoc, F.fac]
    exact pullback.lift_fst _ _ _
  have hn : F.i ≫ n = i := by
    unfold n
    rw [← Category.assoc, F.fac]
    exact pullback.lift_snd _ _ _
  have h : m ≫ p = n ≫ q := by unfold m n; rw [Category.assoc, Category.assoc, pullback.condition]
  have : Fibration F.p := (fibration_iff _).mpr F.hp
  have : WeakEquivalence F.i := (weakEquivalence_iff _).mpr F.hi.2
  have : Fibration (pullback.fst p q) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback p q).flip (mem_fibrations q))
  have : Fibration (pullback.snd p q) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback p q) (mem_fibrations p))
  have : WeakEquivalence m := weakEquivalence_of_precomp_of_fac hm
  have : WeakEquivalence n := weakEquivalence_of_precomp_of_fac hn
  let c := IsPullback.of_hasPullback m u
  let d := pullback.fst m u
  let z := pullback.snd m u
  have cz : d ≫ m = z ≫ u := c.w
  let y := b.lift (d ≫ n) (z ≫ l) (by
    rw [Category.assoc, ← h, ← Category.assoc, cz, Category.assoc, a.w, Category.assoc])
  have yv : y ≫ v = d ≫ n := b.lift_fst _ _ _
  have yr : y ≫ r = z ≫ l := b.lift_snd _ _ _
  have byn : IsPullback d y n v := by
    apply IsPullback.of_bot _ yv.symm b
    rw [yr, ← h]
    exact c.paste_vert a
  have wz : WeakEquivalence z :=
    ((mem_trivialFibrations_iff _).mp ((trivialFibrations _).of_isPullback c
      (mem_trivialFibrations m))).2
  have wy : WeakEquivalence y :=
    ((mem_trivialFibrations_iff _).mp ((trivialFibrations _).of_isPullback byn
      (mem_trivialFibrations n))).2
  let j := c.lift (u ≫ F.i) (𝟙 U) (by rw [Category.assoc, hm, Category.id_comp, Category.comp_id])
  have jd : j ≫ d = u ≫ F.i := c.lift_fst _ _ _
  have jz : j ≫ z = 𝟙 U := c.lift_snd _ _ _
  have : WeakEquivalence j := weakEquivalence_of_postcomp_of_fac jz
  have hy : j ≫ y = k := by
    apply b.hom_ext
    · rw [Category.assoc, yv, ← Category.assoc, jd, Category.assoc, hn, e]
    · rw [Category.assoc, yr, ← Category.assoc, jz, Category.id_comp, e']
  rw [← hy]
  infer_instance
end Brown

variable {B : Cubes.{u}} {p q : Over B} (i : p ⟶ q) (x : Over B)

abbrev first (x p : Over B) := pullback.fst x.hom p.hom
abbrev second (x p : Over B) := pullback.snd x.hom p.hom

theorem act_first : ((act i).app x).left ≫ first x q = first x p :=
  pullback.lift_fst _ _ _

theorem act_second : ((act i).app x).left ≫ second x q = second x p ≫ i.left :=
  pullback.lift_snd _ _ _

theorem act_square : IsPullback (second x p) ((act i).app x).left i.left (second x q) := by
  refine IsPullback.of_bot ?_ (act_second i x).symm (IsPullback.of_hasPullback _ _).flip
  rw [Over.w, act_first]
  exact (IsPullback.of_hasPullback _ _).flip

theorem trivial [Mono i.left] [h : WeakEquivalence i.left] (hp : RowFib p.hom)
    (hq : RowFib q.hom) : trivialCofibrations _ ((act i).app x).left := by
  rw [mem_trivialCofibrations_iff, cof_iff, weak_iff]
  refine ⟨(act_square i x).mono_snd_of_mono, ?_⟩
  intro j
  have := hp j
  have := hq j
  have := (weak_iff _).mp h j
  exact weak_after_base_change ((IsPullback.of_hasPullback x.hom p.hom).flip.app j)
    ((IsPullback.of_hasPullback x.hom q.hom).flip.app j)
    (NatTrans.congr_app (Over.w i) j) (NatTrans.congr_app (act_second i x) j)
    (NatTrans.congr_app (act_first i x) j)

end Universe.Split
end RSTT.Triangulated
