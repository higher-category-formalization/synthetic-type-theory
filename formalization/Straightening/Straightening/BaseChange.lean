import Straightening.Result
import Straightening.Reflect
import HigherToposTheory.Chapter3.LeftConeStrictificationModel
import HigherToposTheory.Chapter5.BicartesianClassificationDuality

/-!
# Reindexing as a functor and comparison with actual marked pullbacks

Transport precomposition across the equivalence of quasicategories.
At every vertex compare this functor to the literal pullback of the
input marked object. The comparison on objects is a marked Cartesian
equivalence.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalClosed
  Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] Enriched.sliceModel
attribute [local instance] funCat_quasicategory cocart_quasicategory

open Enriched MarkedSSet

variable {S T R : SSet.{u}}

abbrev atVertex (v : (Cocart S) _⦋0⦌) :=
  (coherentNerveVertexEquiv
    (bifibrantSimplicialCategory.{u,u+1,u,u+1} (MarkedSSetOver S.op)) v).down.obj

theorem slice_cartesian (A : MarkedSSetOver S) [IsFibrant A] : IsCartesianFibrant A := by
  have h : IsFibrant A := inferInstance
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp, trivialCofibrations,
    (models S).sliceCof, (models S).sliceWeak] at h
  intro X Y i hi hw f
  let sq : CommSq f i (terminal.from A) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨g⟩ := ((h i ⟨hi, hw⟩).sq_hasLift sq).exists_lift
  exact ⟨g.l, g.fac_left⟩

theorem fibrant_atVertex (v : (Cocart S) _⦋0⦌) : IsCartesianFibrant (atVertex v) :=
  slice_cartesian _

theorem vertex_marked_iff {X Y : MarkedSSetOver S}
    (hX : IsCartesianFibrant X) (hY : IsCartesianFibrant Y) :
    CartesianFibrationsEquivalent X.hom.hom Y.hom.hom ↔
      ∃ f : X ⟶ Y, IsCartesianEquivalence f := by
  obtain ⟨_, p, hp, rfl⟩ := eq_natural hX
  obtain ⟨_, q, hq, rfl⟩ := eq_natural hY
  exact marked_iff hp hq

theorem vertex_equivalent {v w : (Cocart S) _⦋0⦌}
    (i : HomotopyCategory.mk v ≅ HomotopyCategory.mk w) :
    CartesianFibrationsEquivalent (projection S v) (projection S w) := by
  obtain ⟨f, hf⟩ := weak_of_vertex_iso
    (sharpSliceEnrichedModelTensors S.op (models S.op).sliceCof (models S.op).sliceWeak) i
  apply (vertex_marked_iff (fibrant_atVertex v) (fibrant_atVertex w)).2
  rw [weakEquivalence_iff, (models S.op).sliceWeak] at hf
  exact ⟨f, hf⟩

def straightened (v : (Cocart S) _⦋0⦌) : lift.obj S ⟶ catInfinity.{u} :=
  functorSimplicialSetVertexEquiv _ _ ((straightenFunctor S).app (op ⦋0⦌) v)

theorem straightened_classifies (v : (Cocart S) _⦋0⦌) :
    ClassifiesCartesianFibration (projection S v) (Diagram.code (straightened v)) := by
  have h := result_classifies S (straightened v)
  unfold result straightened at h
  rw [Equiv.symm_apply_apply] at h
  obtain ⟨i⟩ := (straightening_equivalence S).2.nonempty_vertex_iso v
  exact h.of_cartesianFibrationsEquivalent (fibrant_atVertex v).exists_eq_natural.choose
    (vertex_equivalent i.symm)

def restrict (t : T ⟶ S) : FunCat S ⟶ FunCat T :=
  (pre (lift.map t)).app catInfinity

def reindex (t : T ⟶ S) : Cocart S ⟶ Cocart T :=
  straightenFunctor S ≫ restrict t ≫ unstraightenFunctor T

theorem reindex_unstraighten (t : T ⟶ S) :
    AreHomotopic (unstraightenFunctor S ≫ reindex t) (restrict t ≫ unstraightenFunctor T) := by
  simpa only [reindex, Category.assoc, Category.id_comp] using
    (straightening_equivalence S).1.comp_right (restrict t ≫ unstraightenFunctor T)

theorem reindex_straighten (t : T ⟶ S) :
    AreHomotopic (reindex t ≫ straightenFunctor T) (straightenFunctor S ≫ restrict t) := by
  simpa only [reindex, Category.assoc, Category.comp_id] using
    (straightening_equivalence T).1.comp_left (straightenFunctor S ≫ restrict t)

theorem reindex_id (S : SSet.{u}) :
    AreHomotopic (reindex (𝟙 S)) (𝟙 (Cocart S)) := by
  unfold reindex restrict
  erw [lift.map_id, pre_id, NatTrans.id_app, Category.id_comp]
  exact (straightening_equivalence S).2

theorem reindex_comp (t : T ⟶ S) (r : R ⟶ T) :
    AreHomotopic (reindex t ≫ reindex r) (reindex (r ≫ t)) := by
  have h := (reindex_straighten t).comp_right (restrict r ≫ unstraightenFunctor R)
  simpa only [reindex, restrict, lift.map_comp, pre_map, NatTrans.comp_app, Category.assoc] using h

theorem reindex_vertex (t : T ⟶ S) (v : (Cocart S) _⦋0⦌) :
    (reindex t).app (op ⦋0⦌) v = result T (lift.map t ≫ straightened v) := by
  have h : lift.map t ≫ straightened v =
      functorSimplicialSetVertexEquiv _ _
        ((restrict t).app (op ⦋0⦌) ((straightenFunctor S).app (op ⦋0⦌) v)) := rfl
  rw [h, result, Equiv.symm_apply_apply]
  rfl

theorem reindex_pullback (t : T ⟶ S) (v : (Cocart S) _⦋0⦌)
    {E : SSet.{u}} {q : E ⟶ T.op} {a : E ⟶ (atVertex v).left.obj}
    (pb : IsPullback a q (projection S v) (opFunctor.map t)) :
    CartesianFibrationsEquivalent q
      (projection T ((reindex t).app (op ⦋0⦌) v)) := by
  rw [reindex_vertex]
  have h := result_classifies T (lift.map t ≫ straightened v)
  rw [Diagram.code_natural] at h
  exact ((straightened_classifies v).of_isPullback pb).cartesianFibrationsEquivalent h

theorem pullback_fibrant (t : T ⟶ S) {X : MarkedSSetOver S}
    (hx : IsCartesianFibrant X) :
    IsCartesianFibrant ((Over.pullback (sharp.map t)).obj X) := by
  obtain ⟨_, p, hp, rfl⟩ := eq_natural hx
  let pb := IsPullback.of_hasPullback p t
  let m := isPullback_naturalHom_of_isPullback pb hp
  let e : MarkedSSetOver.mk (natural (pullback.snd p t)
      (isCartesianFibration_of_isPullback pb hp)) (pullback.snd p t) ≅
      (Over.pullback (sharp.map t)).obj (MarkedSSetOver.mk (natural p hp) p) :=
    Over.isoMk m.isoPullback m.isoPullback_hom_snd
  exact (isCartesianFibrant_natural _ (isCartesianFibration_of_isPullback pb hp)).of_iso e.symm

/-- Comparison to the actual pullback of the original marked object. -/
theorem reindex_marked (t : T ⟶ S) (v : (Cocart S) _⦋0⦌) :
    ∃ f : (Over.pullback (sharp.map (opFunctor.map t))).obj (atVertex v) ⟶
        atVertex ((reindex t).app (op ⦋0⦌) v), IsCartesianEquivalence f := by
  apply (vertex_marked_iff (pullback_fibrant _ (fibrant_atVertex v)) (fibrant_atVertex _)).mp
  exact reindex_pullback t v ((IsPullback.of_hasPullback (atVertex v).hom
    (sharp.map (opFunctor.map t))).map MarkedSSet.forget)

theorem strong_comparison {X Y : MarkedSSetOver S}
    (hX : IsCartesianFibrant X) (hY : IsCartesianFibrant Y)
    (h : ∃ f : X ⟶ Y, IsCartesianEquivalence f) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ X), StronglyHomotopic (f ≫ g) (𝟙 _) ∧
      StronglyHomotopic (g ≫ f) (𝟙 _) := by
  obtain ⟨_, p, hp, rfl⟩ := eq_natural hX
  obtain ⟨_, q, hq, rfl⟩ := eq_natural hY
  obtain ⟨f, hf⟩ := h
  exact ⟨f, exists_strongInverse_of_isCartesianEquivalence hp hq hf⟩

end RSTT.Grothendieck.Straightening
