import HornLifts.Families
import Straightening.Mapping
import Straightening.Enriched
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

/-! # Objects and edges of the marked presentation

The simplicial category is the full bifibrant part of the original
marked slice over the opposite base. Its nerve has no additional choice
of lifts as part of the data of its vertices or edges.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial MonoidalCategory

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open HomotopicalAlgebra MarkedSSet Straightening.Enriched

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory sharpSliceOrdinaryEnrichment sliceModel

abbrev cocartCategory (B : SSet.{u}) :=
  bifibrantSimplicialCategory.{u,u+1,u,u+1} (MarkedSSetOver B.op)

abbrev cocartNerve (B : SSet.{u}) := simplicialNerveFunctor.obj (cocartCategory B)

variable {B X Y : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

def naturalObject (p : X ⟶ B) (hp : IsCocartesianFibration p) : cocartCategory B :=
  ULift.up (⟨MarkedSSetOver.mk (natural (opFunctor.map p) hp) (opFunctor.map p),
    isCofibrant_markedSSetOver B.op (models B.op).sliceCof _,
    Straightening.slice_fibrant (models B.op).sliceCof (models B.op).sliceWeak
      (isCartesianFibrant_natural _ hp)⟩ : BifibrantObject (MarkedSSetOver B.op))

def vertex (p : X ⟶ B) (hp : IsCocartesianFibration p) : (cocartNerve B) _⦋0⦌ :=
  (coherentNerveVertexEquiv (cocartCategory B)).symm (naturalObject p hp)

def marked (v : (cocartNerve B) _⦋0⦌) : MarkedSSetOver B.op :=
  (coherentNerveVertexEquiv (cocartCategory B) v).down.obj

theorem marked_vertex (p : X ⟶ B) (hp : IsCocartesianFibration p) :
    marked (vertex p hp) = (naturalObject p hp).down.obj := by
  unfold marked vertex
  rw [Equiv.apply_symm_apply]

theorem fibrant (v : (cocartNerve B) _⦋0⦌) : IsCartesianFibrant (marked v) := by
  have h : IsFibrant (marked v) := by unfold marked; infer_instance
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp, trivialCofibrations,
    (models B.op).sliceCof, (models B.op).sliceWeak] at h
  intro X Y i hi hw f
  let sq : CommSq f i (terminal.from (marked v)) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨g⟩ := ((h i ⟨hi, hw⟩).sq_hasLift sq).exists_lift
  exact ⟨g.l, g.fac_left⟩

private theorem natural_form (v : (cocartNerve B) _⦋0⦌) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ B.op) (hq : IsCartesianFibration q),
      marked v = MarkedSSetOver.mk (natural q hq) q := by
  let V := marked v
  obtain ⟨hq, hm⟩ := (fibrant v).exists_eq_natural
  refine ⟨_, V.hom.hom, hq, CostructuredArrow.obj_ext (S := 𝟭 MarkedSSet.{u})
    (T := sharp.obj B.op) V (MarkedSSetOver.mk (natural V.hom.hom hq) V.hom.hom) hm ?_⟩
  apply MarkedSSet.hom_ext
  have h : (eqToHom hm).hom = 𝟙 V.left.obj := by
    change MarkedSSet.forget.map (eqToHom hm) = _
    rw [eqToHom_map]
    rfl
  change (eqToHom hm).hom ≫ V.hom.hom = V.hom.hom
  exact (congrArg (· ≫ V.hom.hom) h).trans (Category.id_comp _)

/-- Every vertex is represented up to strict marked isomorphism by a
cocartesian fibration. The isomorphism is the double-opposite counit. -/
theorem represented (v : (cocartNerve B) _⦋0⦌) :
    ∃ (X : SSet.{u}) (p : X ⟶ B) (hp : IsCocartesianFibration p),
      Nonempty (marked (vertex p hp) ≅ marked v) := by
  obtain ⟨Y, q, hq, hv⟩ := natural_form v
  let i := opFunctorCompOpFunctorIso.app Y
  obtain ⟨p, hp⟩ : ∃ p : Y.op ⟶ B, opFunctor.map p = i.hom ≫ q :=
    opEquivalence.functor.map_surjective (X := Y.op) (Y := B) _
  have pb : IsPullback i.hom (opFunctor.map p) q (𝟙 B.op) :=
    IsPullback.of_horiz_isIso ⟨by rw [hp, Category.comp_id]⟩
  have h := isCartesianFibration_of_isPullback pb hq
  refine ⟨Y.op, p, h, ?_⟩
  rw [marked_vertex, hv]
  refine ⟨⟨(naturalOverHomEquiv h hq).symm ⟨Over.homMk i.hom hp.symm,
    fun e => (hq.isCartesianEdge_iff_of_isPullback pb e).mp⟩,
    (naturalOverHomEquiv hq h).symm ⟨Over.homMk i.inv ?_, ?_⟩, ?_, ?_⟩⟩
  · change i.inv ≫ opFunctor.map p = q
    rw [hp, Iso.inv_hom_id_assoc]
  · intro e he
    apply (hq.isCartesianEdge_iff_of_isPullback pb _).mpr
    change IsCartesianEdge q ((e ≫ i.inv) ≫ i.hom)
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact i.hom_inv_id
  · apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact i.inv_hom_id

/-- A map of families, with no requirement of strict preservation of a cleavage. -/
@[ext] structure MapOver (p : X ⟶ B) (q : Y ⟶ B) where
  hom : X ⟶ Y
  over : hom ≫ q = p
  preserves : ∀ e : Δ[1] ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ hom)

theorem op_surj {X : SSet.{u}} (d : Δ[1] ⟶ X.op) :
    ∃ e : Δ[1] ⟶ X, opEdgeMap e = d := by
  obtain ⟨e, he⟩ : ∃ e : Δ[1] ⟶ X, opFunctor.map e = (stdSimplex.opIso ⦋1⦌).hom ≫ d :=
    opEquivalence.functor.map_surjective (X := Δ[1]) (Y := X) _
  refine ⟨e, ?_⟩
  change (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e = d
  rw [he, Iso.inv_hom_id_assoc]

theorem MapOver.op_preserves (f : MapOver p q) (d : Δ[1] ⟶ X.op)
    (hd : IsCartesianEdge (opFunctor.map p) d) :
    IsCartesianEdge (opFunctor.map q) (d ≫ opFunctor.map f.hom) := by
  obtain ⟨e, rfl⟩ := op_surj d
  rw [← opEdgeMap_comp]
  exact f.preserves e hd

def opposite (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) :
    ((naturalObject p hp).down.obj ⟶ (naturalObject q hq).down.obj) ≃ MapOver p q where
  toFun f := by
    let g : X ⟶ Y := (opEquivalence.functor.map_surjective (X := X) (Y := Y) f.left.hom).choose
    have hg : opFunctor.map g = f.left.hom :=
      (opEquivalence.functor.map_surjective (X := X) (Y := Y) f.left.hom).choose_spec
    refine ⟨g, ?_, ?_⟩
    · apply opEquivalence.functor.map_injective
      change opFunctor.map _ = opFunctor.map p
      rw [Functor.map_comp, hg]
      exact congrArg MarkedSSet.Hom.hom (Over.w f)
    · intro e he
      rw [IsCocartesianEdge, opEdgeMap_comp, hg]
      exact f.left.map_mem he
  invFun f := (naturalOverHomEquiv (p := opFunctor.map p) (q := opFunctor.map q) hp hq).symm
    ⟨Over.homMk (opFunctor.map f.hom)
      ((Functor.map_comp _ _ _).symm.trans (congrArg opFunctor.map f.over)), f.op_preserves⟩
  left_inv f := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact (opEquivalence.functor.map_surjective (X := X) (Y := Y) f.left.hom).choose_spec
  right_inv f := by
    apply MapOver.ext
    apply opEquivalence.functor.map_injective
    exact (opEquivalence.functor.map_surjective (X := X) (Y := Y)
      (opFunctor.map f.hom)).choose_spec

/-- All edges with prescribed endpoints, via the enriched Hom vertex. -/
def markedEdges (A C : cocartCategory B) :
    CoherentNerveEdge (C := cocartCategory B) A C ≃ (A.down.obj ⟶ C.down.obj) :=
  (coherentNerveEdgeEquiv (C := cocartCategory B) A C).trans
    (Equiv.ulift.trans ((SSet.unitHomEquiv (sharpMapOver A.down.obj C.down.obj)).symm.trans
      (sharpMapOverUnitEquiv _ _).symm))

def edges (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) :
    CoherentNerveEdge (C := cocartCategory B) (naturalObject p hp) (naturalObject q hq) ≃
      MapOver p q :=
  (markedEdges _ _).trans (opposite hp hq)

end RSTT.Grothendieck.HornLifts
