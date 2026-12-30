import HornLifts.Preserving.Paths
import HigherToposTheory.Chapter2.CartesianFiberSequences

/-! Comparison of fiber spaces over arbitrary families of diagrams. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

section
variable {A D T : SSet.{u}} {j : A ⟶ D} {p : X ⟶ D} {q : Y ⟶ D}

theorem compare_strict (j : A ⟶ D) (z : T ⟶ D)
    (u : X ⟶ A) (hu : trivialKanFibrations u) (w : u ≫ j = p) :
    ∃ r : pullback p z ⟶ pullback j z, trivialKanFibrations r ∧
      r ≫ pullback.snd j z = pullback.snd p z := by
  let r := pullback.lift (pullback.fst p z ≫ u) (pullback.snd p z)
    (show (pullback.fst p z ≫ u) ≫ j = _ from by rw [Category.assoc,w,pullback.condition])
  have a : r ≫ pullback.snd j z = pullback.snd p z := pullback.lift_snd ..
  have b : r ≫ pullback.fst j z = pullback.fst p z ≫ u := pullback.lift_fst ..
  have s : IsPullback (r ≫ pullback.snd j z) (pullback.fst p z) z (u ≫ j) := by
    rw [a,w]
    exact (IsPullback.of_hasPullback p z).flip
  exact ⟨r,trivialKanFibrations.of_isPullback
    (s.of_right b (IsPullback.of_hasPullback j z).flip).flip hu,a⟩

/-- Two trivial fibrations over the same subobject yield equivalent
pullbacks along *any* map into the ambient simplicial set. -/
theorem compare_pullback (j : A ⟶ D) [Mono j] (z : T ⟶ D)
    (u : X ⟶ A) (hu : trivialKanFibrations u) (w : u ≫ j = p)
    (v : Y ⟶ A) (hv : trivialKanFibrations v) (e : v ≫ j = q)
    (l : pullback p z ⟶ pullback q z) (hl : l ≫ pullback.snd q z = pullback.snd p z) :
    simplicialGeometricWeakEquivalences l := by
  obtain ⟨r,hr,t⟩ := compare_strict j z u hu w
  obtain ⟨s,hs,d⟩ := compare_strict j z v hv e
  have k : l ≫ s = r := (cancel_mono (pullback.snd j z)).mp (by rw [Category.assoc,d,hl,t])
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply simplicialGeometricWeakEquivalences.of_postcomp l s
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hs)
  rw [k]
  exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations hr
end

open HomotopicalAlgebra MonoidalClosed
open scoped SSet.modelCategoryQuillen

variable (B : SSet.{u}) (L : SSet.{u+1})

instance coreInclusion_fibration : Fibration (coreInclusion B L) := by
  rw [← selectedIso_ι]
  infer_instance

/-- Compute the mapping-path endpoint of the inclusion using only
the geometry of the selected diagrams. -/
theorem restriction_factor :
    ∃ p : SimplicialMappingPath.obj (coreInclusion B L) ⟶ preservingCore B L,
      trivialKanFibrations p ∧ p ≫ coreInclusion B L =
        SimplicialMappingPath.target (coreInclusion B L) := by
  have := preserving_quasicategory B
  have : ((ihom L).obj (preserving B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (preservingCore B L).KanComplex := equivalenceCore_kanComplex _
  have t := path_factor (𝟙 (preservingCore B L)) (coreInclusion B L)
    (simplicialGeometricWeakEquivalences.of_isIso _)
  rwa [Category.id_comp] at t

variable {B L} {T : SSet.{u+1}}


section

variable {D : SSet.{u+1}} (F : D ⟶ unrestrictedCore B L)
  (factor : ∃ p : SimplicialMappingPath.obj F ⟶ preservingCore B L,
    trivialKanFibrations p ∧ p ≫ coreInclusion B L = SimplicialMappingPath.target F)

include factor in
theorem family_criterion (z : T ⟶ unrestrictedCore B L) :
    trivialKanFibrations (pullback.snd (SimplicialMappingPath.target F) z) ↔
      ∀ t : T _⦋0⦌, Selected B L (z.app _ t) := by
  obtain ⟨p,hp,w⟩ := factor
  rw [← range_le_vertexSpannedSubcomplex_iff]
  change _ ↔ Subcomplex.range z ≤ selected B L
  constructor
  · intro h
    obtain ⟨s,hs⟩ := exists_section_of_trivialKanFibrations h
    let g := s ≫ pullback.fst (SimplicialMappingPath.target F) z ≫ p
    have e : g ≫ coreInclusion B L = z := by
      unfold g
      rw [Category.assoc,Category.assoc,w,pullback.condition,← Category.assoc]
      exact (congrArg (· ≫ z) hs).trans (Category.id_comp _)
    rw [← selected_range,← e]
    rintro n _ ⟨k,rfl⟩
    exact ⟨g.app n k,rfl⟩
  · intro h
    let v := Subcomplex.lift z h ≫ (selectedIso B L).inv
    refine pullback_trivial (coreInclusion B L) p hp w v ?_
    unfold v
    rw [Category.assoc,← selectedIso_ι,Iso.inv_hom_id_assoc,Subcomplex.lift_ι]

variable (v : (unrestrictedCore B L) _⦋0⦌)

/-- The fiber is formed in spaces. Its path coordinate is an actual
one-simplex of the unrestricted core of diagrams. -/
abbrev comparisonFiber :=
  pullback (SimplicialMappingPath.target F)
    (SSet.const v : 𝟙_ SSet.{u+1} ⟶ unrestrictedCore B L)

private theorem const_zero {T D : SSet.{u+1}} (v : D _⦋0⦌) (t : T _⦋0⦌) :
    (SSet.const v : T ⟶ D).app _ t = v := by
  change D.map (⦋0⦌.const ⦋0⦌ 0).op v = v
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _),op_id,CategoryTheory.Functor.map_id]
  rfl

include factor in
theorem comparison_trivial (h : Selected B L v) :
    trivialKanFibrations (terminal.from (comparisonFiber F v)) := by
  let z : 𝟙_ SSet.{u+1} ⟶ unrestrictedCore B L := SSet.const v
  have e := (family_criterion F factor z).mpr (fun t => by
    unfold z
    simpa only [const_zero] using h)
  have : IsIso (terminal.from (𝟙_ SSet.{u+1})) :=
    isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit terminalIsTerminal _
  rw [show terminal.from (comparisonFiber F v) = pullback.snd (SimplicialMappingPath.target F) z ≫ terminal.from _ from
    terminal.hom_ext _ _]
  exact trivialKanFibrations.comp_mem _ _ e (trivialKanFibrations.of_isIso _)

include factor in
theorem comparison_contractible (h : Selected B L v) :
    (comparisonFiber F v).KanComplex ∧ IsWeaklyContractible (comparisonFiber F v) := by
  have r := comparison_trivial F factor v h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at r
  have : (comparisonFiber F v).KanComplex := (isFibrant_iff _).mp
    ((SSet.modelCategoryQuillen.fibration_iff _).mpr
      (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ r))
  exact ⟨this,(isWeaklyContractible_iff_shared _).mpr
    ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).mpr r)⟩

include factor in
theorem comparison_nonempty_iff :
    Nonempty ((comparisonFiber F v) _⦋0⦌) ↔ Selected B L v := by
  let z : 𝟙_ SSet.{u+1} ⟶ unrestrictedCore B L := SSet.const v
  let t := SimplicialMappingPath.target F
  constructor
  · rintro ⟨k⟩
    obtain ⟨p,hp,h⟩ := factor
    have e : (p ≫ coreInclusion B L).app _ ((pullback.fst t z).app _ k) = v := by
      change (pullback.fst t z ≫ p ≫ coreInclusion B L).app _ k = v
      rw [h,pullback.condition]
      change z.app _ ((pullback.snd t z).app _ k) = v
      exact const_zero _ _
    have w : v ∈ (Subcomplex.range (coreInclusion B L)).obj (op ⦋0⦌) :=
      ⟨p.app _ ((pullback.fst t z).app _ k),e⟩
    rwa [selected_range,selected,mem_vertexSpannedSubcomplex_zero_iff] at w
  · intro h
    have q := (family_criterion F factor z).mpr (fun k => by
      unfold z
      simpa only [const_zero] using h)
    obtain ⟨s,_⟩ := exists_section_of_trivialKanFibrations q
    exact ⟨s.app _ PUnit.unit⟩

end

abbrev liftsOver (z : T ⟶ unrestrictedCore B L) :=
  pullback.snd (SimplicialMappingPath.target (coreInclusion B L)) z

theorem liftsOver_iff (z : T ⟶ unrestrictedCore B L) :
    trivialKanFibrations (liftsOver z) ↔ ∀ t : T _⦋0⦌, Selected B L (z.app _ t) :=
  family_criterion _ (restriction_factor B L) z

abbrev liftFiber (v : (unrestrictedCore B L) _⦋0⦌) :=
  comparisonFiber (coreInclusion B L) v

theorem liftFiber_iff (v : (unrestrictedCore B L) _⦋0⦌) :
    Nonempty ((liftFiber v) _⦋0⦌) ↔ Selected B L v :=
  comparison_nonempty_iff _ (restriction_factor B L) v

theorem liftFiber_contractible (v : (unrestrictedCore B L) _⦋0⦌)
    (h : Selected B L v) : (liftFiber v).KanComplex ∧ IsWeaklyContractible (liftFiber v) :=
  comparison_contractible _ (restriction_factor B L) v h

end RSTT.Grothendieck.HornLifts.Diagrams
