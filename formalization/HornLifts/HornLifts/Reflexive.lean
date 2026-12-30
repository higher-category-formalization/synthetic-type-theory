import HornLifts.Detection

/-! # Recover every strict horn using the reflexive path -/

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CartesianTriangle (read read_pack read_injective)
open HigherToposTheory (trivialKanFibrations trivialKanFibrations_eq_rlp_monomorphisms)
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
set_option backward.isDefEq.respectTransparency false

variable {Y : SSet.{u}} {q : Y ⟶ Δ[1]} {a : Δ[1] ⟶ Y}

/-- A monotone triangle ending with the full interval has to repeat its
first vertex. No extra choice of a triangle in the base is present. -/
theorem fixedBase {b : (Δ[2] : SSet.{u}) ⟶ Δ[1]}
    (e : stdSimplex.δ 0 ≫ b = 𝟙 _) : b = stdSimplex.σ 0 := by
  obtain ⟨f, rfl⟩ : ∃ f : ⦋2⦌ ⟶ ⦋1⦌, stdSimplex.map f = b :=
    ⟨stdSimplex.fullyFaithful.preimage b, stdSimplex.fullyFaithful.map_preimage b⟩
  have h : SimplexCategory.δ 0 ≫ f = 𝟙 _ := by
    apply stdSimplex.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact e
  have h₁ : f.toOrderHom 1 = 0 := congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => g.toOrderHom 0) h
  have h₂ : f.toOrderHom 2 = 1 := congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => g.toOrderHom 1) h
  change stdSimplex.map f = stdSimplex.map _
  congr 1
  ext i
  fin_cases i
  · have he := f.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
    exact le_antisymm (he.trans h₁.le) (Fin.zero_le _)
  · exact congrArg Fin.val h₁
  · exact congrArg Fin.val h₂

variable (ha : a ≫ q = 𝟙 _) (b : Data q a 0)
include ha

theorem Data.base_unique : b.base = stdSimplex.σ 0 :=
  fixedBase (b.last_eq.trans ha)

theorem Data.side_over : b.side ≫ q = 𝟙 _ := by
  rw [← b.side_eq, b.base_unique ha]
  exact middleDeg 0

def Data.reflexive : Input q a where
  over := ha
  other := b.side
  other_over := b.side_over ha
  path := stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 ≫ a
  vertical := by rw [Category.assoc, Category.assoc, ha, Category.comp_id]
  first := by
    rw [← Category.assoc, ← Category.assoc, b.end_eq]
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  last := by
    rw [← Category.assoc, ← Category.assoc]
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]

def Data.reflexiveTriangle : Δ[0] ⟶ (b.reflexive ha).transports :=
  (b.reflexive ha).inner.triangles.symm ⟨stdSimplex.σ 1 ≫ b.side, by
    rw [← Category.assoc, lastDegOne, Category.assoc, b.end_eq]
    change _ = _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 ≫ a
    rw [← Category.assoc _ (stdSimplex.isTerminalObj₀.from _),
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.σ 0)],
    by rw [← Category.assoc, faceDeg, Category.id_comp]; rfl, by
    rw [Category.assoc, b.side_over ha, Category.comp_id]; rfl⟩

theorem Data.reflexive_normalize :
    b.reflexiveTriangle ha ≫ (b.reflexive ha).normalize = b.point := by
  let d := b.reflexive ha
  let k := b.reflexiveTriangle ha
  have w : read (k ≫ pullback.fst (restrict q d.seam 1) d.inner.point) =
      stdSimplex.σ 1 ≫ b.side := by
    change (d.inner.triangles k).val = _
    unfold k reflexiveTriangle d
    rw [Equiv.apply_symm_apply]
  change k ≫ d.normalize = _
  apply pullback.hom_ext
  · apply read_injective
    rw [Category.assoc, Input.normalize, pullback.lift_fst, ← Category.assoc k,
      readRestrictTo, w, ← Category.assoc, middleDeg, Category.id_comp, b.point_fst]
  · apply read_injective
    rw [Category.assoc, Input.normalize, pullback.lift_snd, ← Category.assoc k,
      stdSimplex.isTerminalObj₀.hom_ext (k ≫ pullback.snd _ _) (𝟙 _), Category.id_comp,
      Input.outerBase, read_pack, b.point_snd, b.base_unique ha]

theorem pathTest_iff [InnerFibration q] :
    PathTest q a ↔ HigherToposTheory.IsCartesianEdge q a := by
  refine ⟨fun h => strict_iff.mpr fun d => ?_, pathTest_of_cartesian⟩
  let D := d.reflexive ha
  have hD := D.trivial_iff.mp (h D)
  have hk : trivialKanFibrations (pullback.snd (restrict q a 0) d.point) := by
    rw [← d.reflexive_normalize ha]
    exact trivialKanFibrations.of_isPullback
      (IsPullback.of_right' (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)) hD
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hk
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [show terminal.from d.space = pullback.snd (restrict q a 0) d.point ≫ terminal.from _
    from terminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hk (MorphismProperty.of_isIso _ _)

omit ha in
/-- Local dependent-horn test after pulling back along the given base edge. -/
def Local {X S : SSet.{u}} (p : X ⟶ S) (e : Δ[1] ⟶ X) : Prop :=
  PathTest (pullback.snd p (e ≫ p)) (HigherToposTheory.locallyCartesianEdgeLift p e)

omit ha in
theorem local_iff {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (e : Δ[1] ⟶ X) :
    Local p e ↔ HigherToposTheory.IsLocallyCartesianEdge p e :=
  pathTest_iff (pullback.lift_snd _ _ _)

end RSTT.Grothendieck.HornLifts
