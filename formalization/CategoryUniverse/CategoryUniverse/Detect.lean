import ReedyModel.Proper
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.CompleteSegalSpaces.HorizontalColumnCounit
import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts

/-!
# Detecting levelwise weak equivalences of complete Segal spaces

The first vertex compares each horizontal column to the zero row. We
factor a map and then the relative fold by a monomorphism followed by a
Reedy trivial fibration. In both cases the mono is categorical anodyne
on each column. The two extension problems use completeness of the
source and target respectively.
-/

open CategoryTheory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces HigherToposTheory
open RSTT.Simplicial.Transfer.Reedy

noncomputable section
universe u
namespace RSTT.CategoryUniverse.Detect

set_option backward.isDefEq.respectTransparency false

local instance model : ModelCategory SSet.{u} := kanQuillenModelCategory
variable {X Y Z : BisimplicialSet.{u}}

theorem columns (hx : IsReedyFibrant X) (hy : IsReedyFibrant Y) (f : X ⟶ Y)
    (h : SSet.categoricalEquivalences (rowZero.map f)) (n : ℕ) :
    SSet.categoricalEquivalences ((horizontalColumnFunctor n).map f) := by
  let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  have eq : (horizontalColumnFunctor n).map f ≫ (transposeSimplicialSpace Y).map v =
      (transposeSimplicialSpace X).map v ≫ rowZero.map f :=
    (horizontalColumnFunctors.flip.map f).naturality v |>.symm
  refine SSet.categoricalEquivalences.of_postcomp _ _
    (SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_horizontalColumn_firstVertex hy n)) ?_
  rw [eq]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_horizontalColumn_firstVertex hx n)) h

abbrev columnAnodyne (i : X ⟶ Y) :=
  ∀ n, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i)

/-- The vertical matching maps of a complete Segal space lift every
categorical anodyne extension, also in their relative form over a point. -/
private theorem matching {T : BisimplicialSet.{u}} (ht : IsTerminal T)
    (hx : IsCompleteSegalSpaceSpec X) (p : transposeSimplicialSpace X ⟶ T) (n : ℕ) :
    SSet.categoricalFibrations (relativeMatchingMap p n) := by
  let C := transposeSimplicialSpace X
  have : IsIso (matchingMap T n) := isIso_of_isTerminal
    (ht.isTerminalObj ((CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet).obj (op ⦋n⦌)) T)
    (ht.isTerminalObj (horizontalWeightedLimitFunctor ∂Δ[n]) T) _
  let π := pullback.fst (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap T n)
  have e : CategoryTheory.Arrow.mk (relativeMatchingMap p n) ≅
      CategoryTheory.Arrow.mk (horizontalRestriction C (SSet.boundary n).ι) :=
    CategoryTheory.Arrow.isoMk (horizontalWeightedLimitStdSimplex C n).symm (asIso π) (by
      change matchingMap C n = relativeMatchingMap p n ≫ π
      rw [relativeMatchingMap, pullback.lift_fst])
  apply (SSet.categoricalFibrations.arrow_mk_iso_iff e).mpr
  have : SSet.Quasicategory (horizontalWeightedLimit C ∂Δ[n]) :=
    quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hx.1 _
  exact SSet.categoricalFibrations_of_quasicategoryIsofibrations
    (((isCompleteSegalSpaceSpec_iff_transpose_isofibrations X).mp hx).2 (SSet.boundary n).ι)

private theorem extend {i : X ⟶ Y} (hi : columnAnodyne i)
    (hz : IsCompleteSegalSpaceSpec Z) (a : X ⟶ Z) :
    ∃ b : Y ⟶ Z, i ≫ b = a := by
  let F := (CategoryTheory.Functor.flipping (C := SimplexCategoryᵒᵖ)
    (D := SimplexCategoryᵒᵖ) (E := Type u)).functor
  have : HasLiftingProperty i (terminal.from Z) := by
    apply (F.hasLiftingProperty_iff_of_isEquivalence _ _).mp
    apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching hi
    exact matching (terminalIsTerminal.isTerminalObj F _) hz _
  let s : CommSq a i (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact ⟨s.lift, s.fac_left⟩

section
variable [M : ModelCategory BisimplicialSet.{u}] (c : Compatible M)

include c

private theorem trivial_columns (hy : IsReedyFibrant Y) {q : Z ⟶ Y}
    (hq : trivialFibrations _ q) :
    IsReedyFibrant Z ∧ ∀ n, SSet.categoricalEquivalences ((horizontalColumnFunctor n).map q) := by
  have hq' := (c.fib q).mp ((mem_trivialFibrations_iff q).mp hq).1
  have hz : IsReedyFibrant Z := (isReedyFibration_iff_isReedyFibrant_of_isTerminal
    terminalIsTerminal (q ≫ terminal.from Y)).mp (isReedyFibration_comp hq'
      ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal _).mpr hy))
  exact ⟨hz, columns hz hy q (SSet.categoricalEquivalence_of_rlp_monomorphisms
    (rowZero_rlp_monomorphisms_of_isReedyTrivialFibration ((c.triv _).mp hq)))⟩

/-- Two extensions across a columnwise anodyne map agree on weak equivalence.
The relative fold makes this comparison without assuming the pushout fibrant. -/
private theorem compare (hz : IsReedyFibrant Z) {i : X ⟶ Z} (hi : columnAnodyne i)
    (hy : IsCompleteSegalSpaceSpec Y) {a b : Z ⟶ Y} (e : i ≫ a = i ≫ b)
    (ha : weakEquivalences _ a) : weakEquivalences _ b := by
  let fold : pushout i i ⟶ Z := pushout.desc (𝟙 _) (𝟙 _) rfl
  let d := factorizationData (cofibrations _) (trivialFibrations _) fold
  have hm : Mono d.i := (show monomorphisms _ d.i from c.cof ▸ d.hi)
  have left : pushout.inl i i ≫ d.i ≫ d.p = 𝟙 _ := by
    rw [d.fac]
    exact pushout.inl_desc _ _ _
  have right : pushout.inr i i ≫ d.i ≫ d.p = 𝟙 _ := by
    rw [d.fac]
    exact pushout.inr_desc _ _ _
  have hd : columnAnodyne d.i := by
    intro n
    let C := horizontalColumnFunctor.{u} n
    have hr := SSet.categoricalAnodyneExtensions_of_isPushout
      (C.map_isPushout (IsPushout.of_hasPushout i i)) (hi n)
    refine ⟨inferInstance, SSet.categoricalEquivalences.of_precomp _ _ hr.2 ?_⟩
    refine SSet.categoricalEquivalences.of_postcomp _ _ ((trivial_columns c hz d.hp).2 n) ?_
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, right, CategoryTheory.Functor.map_id]
    exact SSet.categoricalEquivalences.id_mem _
  obtain ⟨g, hg⟩ := extend hd hy (pushout.desc a b e)
  have fact : ∀ j : Z ⟶ pushout i i, j ≫ d.i ≫ d.p = 𝟙 _ →
      weakEquivalences _ (j ≫ d.i) := by
    intro j h
    refine (weakEquivalences _).of_postcomp _ _ d.hp.2 ?_
    rw [Category.assoc, h]
    exact (weakEquivalences _).id_mem _
  have hw : weakEquivalences _ g := by
    refine (weakEquivalences _).of_precomp _ _ (fact _ left) ?_
    rwa [Category.assoc, hg, pushout.inl_desc]
  have hb := (weakEquivalences _).comp_mem _ _ (fact _ right) hw
  rwa [Category.assoc, hg, pushout.inr_desc] at hb

end

/-- Between complete Segal spaces, a categorical equivalence on the
zero row is already a Kan–Quillen weak equivalence at every level. -/
theorem levelwise (hx : IsCompleteSegalSpaceSpec X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : X ⟶ Y) (h : SSet.categoricalEquivalences (rowZero.map f)) :
    diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} f := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  rw [← c.weak]
  let d := factorizationData (cofibrations _) (trivialFibrations _) f
  have hm : Mono d.i := (show monomorphisms _ d.i from c.cof ▸ d.hi)
  have hi : columnAnodyne d.i := by
    intro n
    refine ⟨inferInstance, SSet.categoricalEquivalences.of_postcomp _ _
      ((trivial_columns c hy.1.1 d.hp).2 n) ?_⟩
    rw [← Functor.map_comp, d.fac]
    exact columns hx.1.1 hy.1.1 f h n
  obtain ⟨r, hr⟩ := extend hi hx (𝟙 X)
  have he : d.i ≫ d.p = d.i ≫ r ≫ f := by rw [d.fac, ← Category.assoc, hr, Category.id_comp]
  have hw := compare c (trivial_columns c hy.1.1 d.hp).1 hi hy he d.hp.2
  have ret : RetractArrow f (r ≫ f) :=
    { i := Arrow.homMk d.i (𝟙 Y) (by simp [← Category.assoc, hr])
      r := Arrow.homMk r (𝟙 Y) (by simp)
      retract := by ext <;> simp [hr] }
  exact MorphismProperty.of_retract ret hw

/-- Preservation by the zero row only requires Reedy fibrancy. Brown
factorization reduces this direction to two Reedy trivial fibrations. -/
theorem row (hx : IsReedyFibrant X) (hy : IsReedyFibrant Y) (f : X ⟶ Y)
    (h : diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} f) :
    SSet.categoricalEquivalences (rowZero.map f) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have fibrant {A : BisimplicialSet.{u}} (ha : IsReedyFibrant A) : IsFibrant A :=
    (isFibrant_iff A).mpr ((c.fib _).mpr
      ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal _).mpr ha))
  have trivial {A B : BisimplicialSet.{u}} (p : A ⟶ B) (hp : trivialFibrations _ p) :
      SSet.categoricalEquivalences (rowZero.map p) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rowZero_rlp_monomorphisms_of_isReedyTrivialFibration ((c.triv _).mp hp))
  have := fibrant hx
  have := fibrant hy
  have : WeakEquivalence f := (weakEquivalence_iff _).mpr (c.weak.symm ▸ h)
  let d : FibrantBrownFactorization f := Classical.arbitrary _
  rw [← d.fac, Functor.map_comp]
  refine SSet.categoricalEquivalences.comp_mem _ _ ?_ (trivial d.p (mem_trivialFibrations _))
  refine SSet.categoricalEquivalences.of_postcomp _ _ (trivial d.r (mem_trivialFibrations _)) ?_
  rw [← Functor.map_comp, d.i_r, CategoryTheory.Functor.map_id]
  exact SSet.categoricalEquivalences.id_mem _

theorem levelwise_iff (hx : IsCompleteSegalSpaceSpec X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : X ⟶ Y) :
    diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} f ↔
      SSet.categoricalEquivalences (rowZero.map f) :=
  ⟨row hx.1.1 hy.1.1 f, levelwise hx hy f⟩

end RSTT.CategoryUniverse.Detect
