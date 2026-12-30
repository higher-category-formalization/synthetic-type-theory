import Cocartesian.Transfer
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification

/-!
# Local choices from arbitrary cocartesian fibrations

Lift the entire family as one edge of a functor category. HTT 3.1.2.1
detects the Cartesian property at each vertex. This implements the
converse of the comparison with external cocartesian geometry.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck

variable {X S : SSet.{u}} {p : X ⟶ S}

open CartesianMonoidalCategory MonoidalClosed

theorem Dual.choose (hp : IsCartesianFibration p) : Dual.Selection p := by
  intro T b y ht
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  let π := fst T (Δ[0] : SSet.{u})
  have eq : (T ◁ k) = π ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const]
      have hk : k = SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hk, SSet.comp_const]
  have h : curry (π ≫ y) ≫ (ihom T).map p = k ≫ curry b := by
    rw [← curry_natural_right, ← curry_natural_left, eq, Category.assoc, Category.assoc, ht]
  obtain ⟨e, he, hq, hc⟩ := (isCartesianFibration_ihom_map hp T).2 (curry b) (curry (π ≫ y)) h
  refine ⟨uncurry e, ?_, ?_, fun t ↦ ?_⟩
  · let s : T ⟶ T ⊗ Δ[0] := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    have hπ : π ≫ ι₁ ≫ uncurry e = π ≫ y := by
      rw [← Category.assoc, ← eq, ← uncurry_natural_left, he, uncurry_curry]
    have h' := congrArg (s ≫ ·) hπ
    simp only [← Category.assoc, show s ≫ π = 𝟙 _ from lift_fst _ _, Category.id_comp] at h'
    exact h'
  · rw [← uncurry_natural_right, hq, uncurry_curry]
  · rw [← comp_evalAtVertex]
    exact ((isCartesianEdge_ihom_map_iff hp T e).1 hc t).isLocallyCartesianEdge

theorem coherent_iff [InnerFibration p] : Coherent p ↔ IsCocartesianFibration p :=
  ⟨Coherent.cocartesian, fun h ↦ Dual.choose h⟩

theorem criterion : IsCocartesianFibration p ↔ InnerFibration p ∧ Coherent p := by
  constructor
  · intro hp
    exact ⟨(innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).2
        ((innerFibration_iff _).1 hp.1)), Dual.choose hp⟩
  · rintro ⟨hi,h⟩
    exact h.cocartesian

end RSTT.Grothendieck

end

/-!
# Grothendieck construction over an arbitrary simplicial set

A code b : Sᵒᵖ → Cat∞ᵒᵖ is read in the Cartesian convention. Its
value represents the opposite of the desired fiber. This is important
for diagrams with noninvertible arrows.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck

variable {X S : SSet.{u}} {p : X ⟶ S}

namespace Construction

abbrev Code (S : SSet.{u+1}) := S.op ⟶ ambientOppositeCatInfinity.{u}

variable {B D : SSet.{u+1}} (b : Code B)

abbrev universal := ambientUniversalProjection.{u}.hom

/-- The total object of a family of categories. -/
def total : SSet.{u+1} := (pullback universal b).op

/-- The projection is a map to the given base, using the double-opposite
isomorphism on the base. -/
def projection : total b ⟶ B :=
  opFunctor.map (pullback.snd universal b) ≫ (opFunctorCompOpFunctorIso.app B).hom

def comparison : (total b).op ⟶ ambientUniversalProjection.{u}.left :=
  (opFunctorCompOpFunctorIso.app _).hom ≫ pullback.fst universal b

theorem opposite {T : SSet.{u}} (f : X ⟶ T.op) :
    (opFunctorCompOpFunctorIso.app X).hom ≫ f =
      opFunctor.map (opFunctor.map f ≫ (opFunctorCompOpFunctorIso.app T).hom) := by
  rw [Functor.map_comp]
  symm
  exact opFunctorCompOpFunctorIso.hom.naturality f

/-- In the Cartesian presentation this is a literal pullback. -/
theorem square : IsPullback (comparison b) (opFunctor.map (projection b)) universal b := by
  have h : IsPullback (opFunctorCompOpFunctorIso.app (pullback universal b)).hom
      (opFunctor.map (projection b)) (pullback.snd universal b) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact opposite _⟩
  have ht := h.paste_horiz (IsPullback.of_hasPullback _ _)
  rw [Category.id_comp] at ht
  exact ht

theorem cartesian : IsCartesianFibration (opFunctor.map (projection b)) :=
  isCartesianFibration_of_isPullback (square b) isCartesianFibration_ambientUniversalProjection

theorem cocartesian : IsCocartesianFibration (projection b) := cartesian b

theorem coherent : Coherent (projection b) := Dual.choose (cartesian b)

/-- Restriction of the whole family, including its comparison to
the universal family. In particular this covers vertices and edges. -/
def restrict {T : SSet.{u+1}} (a : T ⟶ B.op) :
    pullback (opFunctor.map (projection b)) a ≅ pullback universal (a ≫ b) :=
  ((IsPullback.of_hasPullback (opFunctor.map (projection b)) a).paste_horiz
    (square b)).isoPullback

theorem restrict_base {T : SSet.{u+1}} (a : T ⟶ B.op) :
    (restrict b a).hom ≫ pullback.snd universal (a ≫ b) =
      pullback.snd (opFunctor.map (projection b)) a := by
  exact IsPullback.isoPullback_hom_snd _

theorem restrict_comparison {T : SSet.{u+1}} (a : T ⟶ B.op) :
    (restrict b a).hom ≫ pullback.fst universal (a ≫ b) =
      pullback.fst (opFunctor.map (projection b)) a ≫ comparison b := by
  exact IsPullback.isoPullback_hom_fst _

/-- Local lifts in the Grothendieck construction are detected after
mapping into the universal total object. -/
theorem local_iff (e : Δ[1] ⟶ total b) : Local (projection b) e ↔
    IsCartesianEdge universal (LeanFormalizations.Quasicategories.opEdgeMap e ≫ comparison b) :=
  (isLocallyCartesianEdge_iff_of_isPullback (square b) _).trans
    (isCartesianFibration_ambientUniversalProjection.isLocallyCartesianEdge_iff _)

end Construction

end RSTT.Grothendieck

end

/-! Comparison in the marked slice, including the strict relative nerve. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Construction

variable {B : SSet.{u+1}} (b : Code B)


def universalMarkedIso :
    Over.mk (MarkedSSet.naturalHom universal.{u} isCartesianFibration_ambientUniversalProjection) ≅
      ambientMarkedUniversalProjection.{u} := by
  let e := ambientMarkedUniversalProjection_eq_natural.{u}.symm
  refine Over.isoMk (eqToIso e) ?_
  apply MarkedSSet.hom_ext
  change MarkedSSet.forget.map (eqToHom e) ≫ universal = universal
  rw [eqToHom_map]
  exact Category.id_comp _

/-- The comparison is an isomorphism in the marked slice for the
universal pullback construction. -/
def markedIso : MarkedSSetOver.mk
    (MarkedSSet.natural (opFunctor.map (projection b)) (cartesian b))
      (opFunctor.map (projection b)) ≅
        (Over.pullback (MarkedSSet.sharp.map b)).obj ambientMarkedUniversalProjection.{u} := by
  have h := MarkedSSet.isPullback_naturalHom_of_isPullback (square b)
    isCartesianFibration_ambientUniversalProjection
  refine Iso.trans ?_ ((Over.pullback (MarkedSSet.sharp.map b)).mapIso universalMarkedIso)
  exact Over.isoMk h.isoPullback h.isoPullback_hom_snd

theorem classified : IsCartesianClassifiedBy (opFunctor.map (projection b)) b :=
  ⟨cartesian b, (markedIso b).hom, MarkedSSet.isCartesianEquivalence_of_isIso _⟩

/-- A strict diagram of arbitrary quasicategories gives the same
classified family up to Cartesian equivalence, with the opposite
convention in HTT 3.2.5.21 made explicit. -/
theorem relative {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
    (hF : ∀ x, (F.obj x).Quasicategory) :
    let p := (SSet.uliftFunctor.{u+1,u}).map (relativeNerveProjection F)
    let k := RelativeNerve.strictQuasicategoryDiagramOppositeNerve F hF
    Coherent p ∧ IsCartesianClassifiedBy (opFunctor.map p) k ∧
      IsCartesianClassifiedBy (opFunctor.map (projection k)) k := by
  have hc := RelativeNerve.isCartesianClassifiedBy_opposite_relativeNerve F hF
  exact ⟨Dual.choose hc.choose, hc, classified _⟩

end RSTT.Grothendieck.Construction

end

/-! Base change of an actual interval correspondence and its two endpoints. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.BaseChange



open IntervalCorrespondence CartesianMonoidalCategory

variable {X Y S T : SSet.{u}} {a : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ T} {b : S ⟶ T}
    (pb : IsPullback a p q b) (e : Δ[1] ⟶ S)

def includeAt {X S : SSet.{u}} (p : X ⟶ S) (e : Δ[1] ⟶ S) (i : Fin 2) :=
  (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
    pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm i))

theorem includeAt_fst (p : X ⟶ S) (e : Δ[1] ⟶ S) (i : Fin 2) :
    includeAt p e i ≫ pullback.fst p e = pullback.fst p (edgeEndpointPoint e i) := by
  unfold includeAt SimplicialCorrespondence.edgeEndpointFiberIso
  rw [Category.assoc, Iso.trans_inv, Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
  simp [pullback.congrHom]

theorem includeAt_snd (p : X ⟶ S) (e : Δ[1] ⟶ S) (i : Fin 2) :
    includeAt p e i ≫ pullback.snd p e = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  rw [includeAt, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

include pb

def side : pullback p e ≅ pullback q (e ≫ b) :=
  ((IsPullback.of_hasPullback p e).paste_horiz pb).isoPullback

theorem point_square (i : Fin 2) :
    IsPullback (pullback.fst p (edgeEndpointPoint e i) ≫ a)
      (pullback.snd p (edgeEndpointPoint e i)) q (edgeEndpointPoint (e ≫ b) i) := by
  have ht := (IsPullback.of_hasPullback p (edgeEndpointPoint e i)).paste_horiz pb
  rw [edgeEndpointPoint, SSet.const_comp] at ht
  exact ht

def point (i : Fin 2) : pullback p (edgeEndpointPoint e i) ≅
    pullback q (edgeEndpointPoint (e ≫ b) i) := (point_square pb e i).isoPullback

theorem side_base : (side pb e).hom ≫ pullback.snd q (e ≫ b) = pullback.snd p e :=
  IsPullback.isoPullback_hom_snd _

theorem endpoint (i : Fin 2) : includeAt p e i ≫ (side pb e).hom =
    (point pb e i).hom ≫ includeAt q (e ≫ b) i := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, includeAt_fst, side, point,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst,
      ← Category.assoc, includeAt_fst]
  · rw [Category.assoc, Category.assoc, side_base, includeAt_snd, includeAt_snd, SSet.comp_const]

/-- Transport the entire Cartesian witness, keeping the specified
functor on the two strict fibers. -/
theorem transport (hq : IsCartesianFibration q)
    (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
    (hg : (ofEdge p e).IsAssociatedRight g) :
    (ofEdge q (e ≫ b)).IsAssociatedRight ((point pb e 1).inv ≫ g ≫ (point pb e 0).hom) := by
  obtain ⟨G,hG⟩ := hg
  let d := (point pb e 1).inv
  have s : includeAt p e 0 ≫ (side pb e).hom =
      (point pb e 0).hom ≫ includeAt q (e ≫ b) 0 := endpoint pb e 0
  have t : includeAt p e 1 ≫ (side pb e).hom =
      (point pb e 1).hom ≫ includeAt q (e ≫ b) 1 := endpoint pb e 1
  let m : pullback p (edgeEndpointPoint e 1) ⊗ Δ[1] ⟶ pullback p e := G.hom
  have hs : ι₀ ≫ m = g ≫ includeAt p e 0 := G.atSource
  have ht : ι₁ ≫ m = includeAt p e 1 := G.atTarget
  have ho : m ≫ pullback.snd p e = snd _ _ := G.over
  refine ⟨⟨d ▷ Δ[1] ≫ m ≫ (side pb e).hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
  · change (d ▷ _ ≫ m ≫ (side pb e).hom) ≫ pullback.snd q (e ≫ b) = _
    rw [Category.assoc, Category.assoc, side_base, ho, whiskerRight_snd]
  · change ι₀ ≫ d ▷ _ ≫ m ≫ (side pb e).hom =
      (d ≫ g ≫ (point pb e 0).hom) ≫ includeAt q (e ≫ b) 0
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, hs, Category.assoc, s, Category.assoc, Category.assoc]
  · change ι₁ ≫ d ▷ _ ≫ m ≫ (side pb e).hom = includeAt q (e ≫ b) 1
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, ht, t]
    exact (point pb e 1).inv_hom_id_assoc _
  · have hv : IsPullback (side pb e).hom (pullback.snd p e) (pullback.snd q (e ≫ b)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [side_base, Category.comp_id]⟩
    have hc := ((hq.isLocallyCartesianFibration.2 (e ≫ b)).isCartesianEdge_iff_of_isPullback
      hv (intervalEdge (d.app _ y) ≫ m)).1 (hG _)
    change IsCartesianEdge (pullback.snd q (e ≫ b))
      (intervalEdge y ≫ d ▷ _ ≫ m ≫ (side pb e).hom)
    rw [← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp]
    rw [Category.assoc] at hc
    exact hc

end RSTT.Grothendieck.BaseChange

end

/-!
# The values and the action on edges

Use the actual fibers, and compare every functor carried by a
Cartesian cylinder. The universal comparison provides equivalences
of the endpoints and a homotopy of the resulting composites.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Construction

variable {B : SSet.{u+1}} (b : Code B)


open BaseChange IntervalCorrespondence

abbrev dual := opFunctor.map (projection b)

/-- The strict fiber of the opposite projection receives a categorical
equivalence from the category named by the code. -/
def value (x : Δ[0] ⟶ B.op) :=
  ambientUniversalFiberComparison (x ≫ b) ≫ (restrict b x).inv

theorem value_equivalence (x : Δ[0] ⟶ B.op) : categoricalEquivalences (value b x) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_ambientUniversalFiberComparison _)
    (categoricalEquivalences.of_isIso _)

theorem exists_action (e : Δ[1] ⟶ B.op) : ∃ g, (ofEdge (dual b) e).IsAssociatedRight g := by
  let M := ofEdge (dual b) e
  have : IsIso M.source := by
    change IsIso (SimplicialCorrespondence.edgeEndpointFiberIso (dual b) e 0).inv
    infer_instance
  exact M.exists_isAssociatedRight_of_isIso_source ((cartesian b).isLocallyCartesianFibration.2 e)

/-- The action on the specified edge agrees up to homotopy with the
functor carried by its code, across categorical equivalences on both
endpoints. These endpoint comparisons can depend on the edge and the chosen functor. -/
theorem action (e : Δ[1] ⟶ B.op)
    (g : pullback (dual b) (edgeEndpointPoint e 1) ⟶
         pullback (dual b) (edgeEndpointPoint e 0))
    (hg : (ofEdge (dual b) e).IsAssociatedRight g) :
    ∃ (u₁ : (ambientMarkedValue (op (ambientOppositeEdgeTarget (e ≫ b)))).obj ⟶
        pullback (dual b) (edgeEndpointPoint e 1))
      (u₀ : (ambientMarkedValue (op (ambientOppositeEdgeSource (e ≫ b)))).obj ⟶
        pullback (dual b) (edgeEndpointPoint e 0)),
      categoricalEquivalences u₁ ∧ categoricalEquivalences u₀ ∧
        AreHomotopic (u₁ ≫ g)
          ((SSet.uliftFunctor.{u+1,u}).map (ambientOppositeEdgeFunctor (e ≫ b)) ≫ u₀) := by
  have h := BaseChange.transport (square b) e isCartesianFibration_ambientUniversalProjection g hg
  obtain ⟨v₁,v₀,h₁,h₀,H⟩ := ambientUniversalEdgePullback_areHomotopic (e ≫ b) _ h
  let i := point (square b) e 1
  let j := point (square b) e 0
  refine ⟨v₁ ≫ i.inv, v₀ ≫ j.inv, categoricalEquivalences.comp_mem _ _ h₁
    (categoricalEquivalences.of_isIso _), categoricalEquivalences.comp_mem _ _ h₀
      (categoricalEquivalences.of_isIso _), ?_⟩
  have h' := AreHomotopic.comp_right j.inv H
  simp only [Category.assoc, i, j, Iso.hom_inv_id, Category.comp_id] at h' ⊢
  erw [Category.assoc _ v₀] at h'
  exact h'

end RSTT.Grothendieck.Construction

end

/-! The actual comparison to the marked Grothendieck construction. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Construction

variable {B : SSet.{u+1}} (b : Code B)

abbrev marked :=
  MarkedSSetOver.mk (MarkedSSet.natural (dual b) (cartesian b)) (dual b)

theorem classified_iff {E : SSet.{u+1}} (p : E ⟶ B) :
    IsCartesianClassifiedBy (opFunctor.map p) b ↔
      ∃ (h : IsCocartesianFibration p)
        (e : MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) h) (opFunctor.map p) ⟶ marked b),
          MarkedSSet.IsCartesianEquivalence e := by
  constructor
  · rintro ⟨h,e,he⟩
    exact ⟨h, e ≫ (markedIso b).inv, (MarkedSSet.cartesianEquivalences _).comp_mem _ _ he
      (MarkedSSet.isCartesianEquivalence_of_isIso (markedIso b).inv)⟩
  · rintro ⟨h,e,he⟩
    exact ⟨h, e ≫ (markedIso b).hom, (MarkedSSet.cartesianEquivalences _).comp_mem _ _ he
      (MarkedSSet.isCartesianEquivalence_of_isIso (markedIso b).hom)⟩

variable {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})
  (hF : ∀ x, (F.obj x).Quasicategory)

open HigherToposTheory.RelativeNerve

/-- The actual map from the relative nerve to the universal construction,
written on opposites with their natural Cartesian markings. -/
def fromRelative :=
  markedRelativeNerveUniversalComparison F hF ≫
    (markedIso (strictQuasicategoryDiagramOppositeNerve F hF)).inv

theorem fromRelative_equivalence : MarkedSSet.IsCartesianEquivalence (fromRelative F hF) :=
  (MarkedSSet.cartesianEquivalences _).comp_mem _ _
    (isCartesianEquivalence_markedRelativeNerveUniversalComparison F hF)
      (MarkedSSet.isCartesianEquivalence_of_isIso
        (markedIso (strictQuasicategoryDiagramOppositeNerve F hF)).inv)

end RSTT.Grothendieck.Construction

end
