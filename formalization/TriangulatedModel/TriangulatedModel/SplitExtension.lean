import TriangulatedModel.Retracts

/-!
# Extending a prescribed retraction

Along any monomorphism into a context carrying an injective display,
an existing retraction extends. Thus adding retractions does not create
a choice of disconnected components. The lifting statement is relative
to every boundary in every vertical parameter.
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

section
variable {L M N W E B : Cubes.{u}} {a : L ⟶ M} {b : L ⟶ N} {c : M ⟶ W} {d : N ⟶ W}

theorem glue [Mono c] [Mono d] (h : IsPullback a b c d)
    (ha : trivialCofibrations _ a) (hd : trivialCofibrations _ d)
    (p : E ⟶ B) [Fibration p] (m : M ⟶ E) (n : N ⟶ E) (w : W ⟶ B)
    (left : m ≫ p = c ≫ w) (right : n ≫ p = d ≫ w) (common : a ≫ m = b ≫ n) :
    ∃ t : W ⟶ E, c ≫ t = m ∧ d ≫ t = n ∧ t ≫ p = w := by
  let po := IsPushout.of_hasPushout a b
  let j := po.desc c d h.w
  have inj : Mono j := po.desc_mono_of_isPullback h
  have : Cofibration j := (cof_iff _).mpr inj
  have hw : trivialCofibrations _ (pushout.inr a b) := by
    rw [← fibrations_llp]
    exact (fibrations _).llp.of_isPushout po.flip (by rw [fibrations_llp]; exact ha)
  have : WeakEquivalence (pushout.inr a b) := (weakEquivalence_iff _).mpr hw.2
  have : WeakEquivalence d := (weakEquivalence_iff _).mpr hd.2
  have : WeakEquivalence j := weakEquivalence_of_precomp_of_fac (po.inr_desc c d h.w)
  let u := po.desc m n common
  have sq : CommSq u j p w := by
    constructor
    apply po.hom_ext
    · unfold j u
      rw [← Category.assoc, ← Category.assoc _ _ w, po.inl_desc, po.inl_desc, left]
    · unfold j u
      rw [← Category.assoc, ← Category.assoc _ _ w, po.inr_desc, po.inr_desc, right]
  have jc : pushout.inl a b ≫ j = c := po.inl_desc _ _ _
  have jd : pushout.inr a b ≫ j = d := po.inr_desc _ _ _
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← jc, Category.assoc, sq.fac_left]
    exact po.inl_desc _ _ _
  · rw [← jd, Category.assoc, sq.fac_left]
    exact po.inr_desc _ _ _
end

variable {B : Cubes.{u}} {p q x y : Over B} (i : p ⟶ q) (j : x ⟶ y)

abbrev changeBase (p : Over B) := ((product p).map j).left

theorem change_first (p : Over B) :
    changeBase j p ≫ first y p = first x p ≫ j.left := pullback.lift_fst _ _ _

theorem change_second (p : Over B) :
    changeBase j p ≫ second y p = second x p := pullback.lift_snd _ _ _

theorem change_square (p : Over B) :
    IsPullback (first x p) (changeBase j p) j.left (first y p) := by
  refine IsPullback.of_bot ?_ (change_first j p).symm (IsPullback.of_hasPullback _ _)
  rw [Over.w, change_second]
  exact IsPullback.of_hasPullback _ _

theorem intersection :
    IsPullback ((act i).app x).left (changeBase j p) (changeBase j q) ((act i).app y).left := by
  refine IsPullback.of_right ?_ (congrArg (fun m => Over.Hom.left m) ((act i).naturality j).symm)
    (change_square j q)
  rw [act_first, act_first]
  exact change_square j p

theorem extend [Mono j.left] [Mono i.left] [WeakEquivalence i.left] (hp : RowFib p.hom)
    (hq : RowFib q.hom) [Fibration (first y p)] (a : x ⟶ object i) :
    ∃ b : y ⟶ object i, j ≫ b = a := by
  have : Mono (changeBase j q) := (change_square j q).mono_snd_of_mono
  have : Mono ((act i).app y).left := (act_square i y).mono_snd_of_mono
  obtain ⟨r,rj,ri,re⟩ := glue (intersection i j) (trivial i x hp hq) (trivial i y hp hq)
      (first y p) (retractMap i x a ≫ changeBase j p) (𝟙 _) (first y q)
      (by rw [Category.assoc, change_first, ← Category.assoc, retractMap_first, change_first])
      ((Category.id_comp _).trans (act_first i y).symm)
      (by rw [← Category.assoc, retractMap_section, Category.id_comp, Category.comp_id])
  refine ⟨ofRetraction i y r ri re, ext x i ?_⟩
  rw [natural]
  apply Over.OverMorphism.ext
  change changeBase j q ≫ (unpack y i _).left = _
  rw [ofRetraction_unpack, ← Category.assoc, rj, Category.assoc, change_second, retractMap_second]

end Universe.Split
end RSTT.Triangulated
