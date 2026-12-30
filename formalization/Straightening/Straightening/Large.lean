import Straightening.Small
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase

/-!
# The size boundary and the large-base comparison

Here X and B live in the universe of Cat∞. The criterion is stated
on the original fibers of p. Taking the opposite appears only in
the implementation of the comparison in the marked slice.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening

open Construction Diagram
set_option backward.isDefEq.respectTransparency false

variable {X B : SSet.{u+1}} {p : X ⟶ B} {F G : B ⟶ catInfinity.{u}}

/-- Recover a map in the covariant orientation. The defining equation
points to the *chosen* marked comparison, so the resulting maps on
all restricted total spaces come from the same global comparison. -/
def Comparison.totalMap (c : Comparison p F) : X ⟶ total (code F) :=
  (opEquivalence.functor.map_surjective c.toDiagram.left.hom).choose

theorem Comparison.op_totalMap (c : Comparison p F) :
    opFunctor.map c.totalMap = c.toDiagram.left.hom :=
  (opEquivalence.functor.map_surjective c.toDiagram.left.hom).choose_spec

theorem Comparison.over (c : Comparison p F) :
    c.totalMap ≫ grothendieck F = p := by
  apply opEquivalence.functor.map_injective
  change opFunctor.map _ = opFunctor.map p
  rw [Functor.map_comp, c.op_totalMap]
  exact congrArg MarkedSSet.Hom.hom (Over.w c.toDiagram)

theorem Comparison.cocartesian (c : Comparison p F) (e : Δ[1] ⟶ X)
    (he : IsCocartesianEdge p e) :
    IsCocartesianEdge (grothendieck F) (e ≫ c.totalMap) := by
  rw [IsCocartesianEdge, LeanFormalizations.Quasicategories.opEdgeMap_comp, c.op_totalMap]
  exact c.toDiagram.left.map_mem he

theorem Comparison.categorical (c : Comparison p F) :
    SimplicialMap.IsCategoricalEquivalence c.totalMap := by
  let a := MarkedSSet.naturalOverHomEquiv (p := opFunctor.map p)
    c.fib (cartesian (code F)) c.toDiagram
  have h := ((cartesianFibrationEquivalence_tfae (p := opFunctor.map p)
    c.fib (cartesian (code F)) a.val.left (Over.w a.val) a.property).out 1 3).mpr
  have e : SimplicialMap.IsCategoricalEquivalence a.val.left := by
    apply h
    change MarkedSSet.IsCartesianEquivalence
      ((MarkedSSet.naturalOverHomEquiv (p := opFunctor.map p) c.fib (cartesian (code F))).symm a)
    dsimp only [a]
    rw [Equiv.symm_apply_apply]
    exact c.forward
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  rw [← categoricalEquivalences_op_iff, c.op_totalMap]
  exact e.categoricalEquivalences

/-- The same comparison restricts to an equivalence along every map,
including each vertex and each simplex of B. -/
theorem Comparison.restrict_categorical (c : Comparison p F)
    {T : SSet.{u+1}} (t : T ⟶ B) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap c.over t) := by
  let hp : IsCartesianFibration (opFunctor.map p) := c.fib
  let hq := cartesian (code F)
  have w : opFunctor.map c.totalMap ≫ opFunctor.map (grothendieck F) = opFunctor.map p :=
    (Functor.map_comp _ _ _).symm.trans (congrArg (opFunctor.map) c.over)
  have h : ∀ e : Δ[1] ⟶ X.op, IsCartesianEdge (opFunctor.map p) e →
      IsCartesianEdge (opFunctor.map (grothendieck F)) (e ≫ opFunctor.map c.totalMap) := by
    rw [c.op_totalMap]
    exact fun _ he ↦ c.toDiagram.left.map_mem he
  have hc : SimplicialMap.IsCategoricalEquivalence (opFunctor.map c.totalMap) :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff _).mpr
      c.categorical.categoricalEquivalences)
  have hc' := ((cartesianFibrationEquivalence_tfae hp hq _ w h).out 1 2).mp hc
  let b := opFunctor.map t
  have hs := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ b) hp
  have hr := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ b) hq
  have hm : SimplicialMap.IsCategoricalEquivalence (baseChangeMap w b) :=
    ((cartesianFibrationEquivalence_tfae hs hr _ (baseChangeMap_snd w b)
      (hp.isCartesianEdge_comp_baseChangeMap w b h)).out 1 2).mpr
        fun s ↦ (isCategoricalEquivalence_baseChangeMap_iterated_iff w b s).mpr (hc' _)
  let e := ((IsPullback.of_hasPullback p t).map opFunctor).isoPullback
  let d := ((IsPullback.of_hasPullback (grothendieck F) t).map opFunctor).isoPullback
  have he : opFunctor.map (baseChangeMap c.over t) ≫ d.hom =
      e.hom ≫ baseChangeMap w b := by
    apply pullback.hom_ext
    · simp only [d, e, b, Category.assoc, IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_fst_assoc, baseChangeMap_fst,
        ← Functor.map_comp]
    · simp only [d, e, b, Category.assoc, IsPullback.isoPullback_hom_snd, baseChangeMap_snd,
        ← Functor.map_comp]
  have hu := (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom).comp hm
  rw [← he] at hu
  exact .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff _).mp
    (((SimplicialMap.IsCategoricalEquivalence.of_isIso d.hom).of_postcomp hu).categoricalEquivalences))

theorem marked_iff {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    CartesianFibrationsEquivalent p q ↔
      ∃ f : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
        MarkedSSetOver.mk (MarkedSSet.natural q hq) q,
        MarkedSSet.IsCartesianEquivalence f :=
  (MarkedSSet.exists_isCartesianEquivalence_iff hp
    (MarkedSSetOver.mk (MarkedSSet.natural q hq) q)
    (MarkedSSet.rlp_markedAnodyne_naturalHom hq)).symm

/-- Over the large base the marked comparison is equivalent to
the universal-pullback predicate in HTT 3.3.2.3. -/
theorem large_iff :
    Nonempty (Comparison p F) ↔
      ClassifiesLargeCartesianFibration (opFunctor.map p) (code F) := by
  let s := square (code F)
  have h := CartesianFibrationsEquivalent.of_iso s.isoPullback s.isoPullback_hom_snd
  have k := h.symm (cartesian (code F)) (isCartesianFibration_ambientPullback _)
  rw [comparison_iff, classified_iff]
  constructor
  · rintro ⟨hp, f, hf⟩
    exact ⟨hp, ((marked_iff (p := opFunctor.map p) hp (cartesian (code F))).mpr
      ⟨f, hf⟩).trans h⟩
  · intro c
    obtain ⟨f, hf⟩ := (marked_iff c.1 (cartesian (code F))).mp (c.2.trans k)
    exact ⟨c.1, f, hf⟩

/-- Every code is obtained from a covariant diagram, up to homotopy. -/
theorem code_surjective (b : Code B) :
    ∃ F : B ⟶ catInfinity.{u}, AreHomotopic b (code F) := by
  obtain ⟨G, h⟩ := opEquivalence.functor.map_surjective (b ≫ catInfinity.oppositeIso.inv)
  have e : opFunctor.map G ≫ catInfinity.oppositeIso.hom = b := by
    change opFunctor.map G = _ at h
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨G ≫ catInfinityOpposite, ?_⟩
  have a := (recover G).op.symm.comp_right catInfinity.oppositeIso.hom
  rw [e] at a
  exact a

/-- Changing variance preserves and reflects homotopies of diagrams. -/
theorem code_homotopic :
    AreHomotopic (code F) (code G) ↔ AreHomotopic F G := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_right catInfinityOpposite).op.comp_right _⟩
  have h' : AreHomotopic (opFunctor.map (F ≫ catInfinityOpposite))
      (opFunctor.map (G ≫ catInfinityOpposite)) := by
    simpa only [Diagram.code, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      h.comp_right catInfinity.oppositeIso.inv
  have : catInfinity.{u}.op.Quasicategory := quasicategory_op
  have a : AreHomotopic (F ≫ catInfinityOpposite) (G ≫ catInfinityOpposite) :=
    (h'.op.comp_left (opFunctorCompOpFunctorIso.inv.app B)).comp_right
      (opFunctorCompOpFunctorIso.hom.app catInfinity.{u})
  exact (recover F).symm.trans ((a.comp_right catInfinityOpposite).trans (recover G))

theorem Comparison.unique (c : Comparison p F) (d : Comparison p G) :
    AreHomotopic F G :=
  code_homotopic.mp ((large_iff.mp ⟨c⟩).areHomotopic (large_iff.mp ⟨d⟩))

theorem Comparison.homotopic_iff (c : Comparison p F) :
    AreHomotopic F G ↔ Nonempty (Comparison p G) :=
  ⟨fun h ↦ large_iff.mpr ((large_iff.mp ⟨c⟩).of_areHomotopic (code_homotopic.mpr h)),
    fun ⟨d⟩ ↦ c.unique d⟩

/-- In particular, equivalent total spaces over B detect equivalence
of diagrams when the comparison preserves the specified edges. -/
theorem grothendieck_iff :
    Nonempty (Comparison (grothendieck F) G) ↔ AreHomotopic F G :=
  (Comparison.homotopic_iff (roundTrip F).some).symm

theorem Comparison.baseChange {X' B' : SSet.{u+1}} {p' : X' ⟶ B'}
    {a : X' ⟶ X} {b : B' ⟶ B} (c : Comparison p F) (pb : IsPullback a p' p b) :
    Nonempty (Comparison p' (b ≫ F)) := by
  have hp := large_iff.mp ⟨c⟩
  have h := pb.map opFunctor
  let q := ambientUniversalProjection.{u}.hom
  let k := opFunctor.map b
  rw [large_iff, code_natural]
  refine ⟨isCartesianFibration_of_isPullback h hp.1, ?_⟩
  exact ((CartesianFibrationsEquivalent.of_iso h.isoPullback h.isoPullback_hom_snd).trans
    (hp.2.pullback_snd hp.1 (isCartesianFibration_ambientPullback _) k)).trans
      (.of_iso (pullbackLeftPullbackSndIso q (code F) k)
        (pullbackLeftPullbackSndIso_hom_snd q (code F) k))

/-- Essential smallness commutes with passage to opposites. -/
private theorem small_op {X Y : SSet.{u+1}} (e : X.op ≅ Y)
    (h : IsEssentiallySmallQuasicategory.{u} X) : IsEssentiallySmallQuasicategory.{u} Y := by
  obtain ⟨Q, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift X).mp h
  refine (isEssentiallySmallQuasicategory_iff_exists_ulift Y).mpr
    ⟨oppositeQuasicategory Q, opFunctor.map f ≫ e.hom,
      .of_categoricalEquivalences _ ?_⟩
  exact categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff f).mpr hf.categoricalEquivalences)
    (categoricalEquivalences.of_isIso _)

private def rev (s : (Δ[0] : SSet.{u+1}) ⟶ B) : (Δ[0] : SSet.{u+1}) ⟶ B.op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s

private def fiberIso (p : X ⟶ B) (s : (Δ[0] : SSet.{u+1}) ⟶ B) :
    (pullback p s).op ≅ pullback (opFunctor.map p) (rev s) := by
  have pb : IsPullback (opFunctor.map (pullback.fst p s))
      (opFunctor.map (pullback.snd p s) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (opFunctor.map p) (rev s) :=
    ((IsPullback.of_hasPullback p s).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [rev])
  exact pb.isoPullback

/-- The original fibers are essentially u-small precisely when
the opposite family has essentially u-small fibers. -/
theorem fibers_op (p : X ⟶ B) :
    (∀ s : (Δ[0] : SSet.{u+1}) ⟶ B.op, IsEssentiallySmallQuasicategory.{u}
      (pullback (opFunctor.map p) s)) ↔
    ∀ s : (Δ[0] : SSet.{u+1}) ⟶ B, IsEssentiallySmallQuasicategory.{u} (pullback p s) := by
  constructor
  · intro h s
    exact small_op (opFunctor.mapIso (fiberIso p s).symm ≪≫
      opFunctorCompOpFunctorIso.app _) (h (rev s))
  · intro h t
    obtain ⟨s, eq⟩ := opEquivalence.functor.map_surjective ((stdSimplex.opIso ⦋0⦌).hom ≫ t)
    have ht : rev s = t := by
      change opFunctor.map s = _ at eq
      rw [rev, eq, Iso.inv_hom_id_assoc]
    exact ht ▸ small_op (fiberIso p s) (h s)

/-- Large cocartesian fibrations admit the marked round trip
exactly under the fiberwise essential smallness hypothesis. -/
theorem exists_comparison_iff (hp : IsCocartesianFibration p) :
    (∃ F : B ⟶ catInfinity.{u}, Nonempty (Comparison p F)) ↔
      ∀ s : (Δ[0] : SSet.{u+1}) ⟶ B,
        IsEssentiallySmallQuasicategory.{u} (pullback p s) := by
  rw [← fibers_op, ← exists_classifiesLargeCartesianFibration_iff (p := opFunctor.map p) hp]
  constructor
  · rintro ⟨F, c⟩
    exact ⟨_, large_iff.mp c⟩
  · rintro ⟨b, hb⟩
    obtain ⟨F, e⟩ := code_surjective b
    exact ⟨F, large_iff.mpr (hb.of_areHomotopic e)⟩

end RSTT.Grothendieck.Straightening
