import HornLifts.Transport
import LeanFormalizations.Quasicategories.KanReplacement

/-! # Contractibility along the path comparison -/

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory (trivialKanFibrations trivialKanFibrations_eq_rlp_monomorphisms
  rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse
  isCartesianEdge_iff_shared)
open scoped Simplicial SSet.modelCategoryQuillen

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts

variable {Y : SSet.{u}} {q : Y ⟶ Δ[1]} {a : Δ[1] ⟶ Y} (d : Input q a)

/-- Every path comparison ranges over a contractible Kan complex of
possible first triangles. -/
theorem Input.transports_trivial [InnerFibration q] :
    trivialKanFibrations (terminal.from d.transports) := by
  have h := inner_trivial d.inner
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  rw [show terminal.from d.transports = pullback.snd _ d.inner.point ≫ terminal.from _ from
    terminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h (MorphismProperty.of_isIso _ _)

theorem Input.kan_transports [InnerFibration q] : d.transports.KanComplex := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact kanComplex_pullback_of_rightFibrations (restrict q d.seam 1)
    (rightFibrations_leftJoinExtensionsRelativeComparison _ _ _) d.inner.point

theorem Input.kan_fillers [InnerFibration q] : d.fillers.KanComplex := by
  have := d.kan_transports
  exact kanComplex_pullback_of_rightFibrations (restrict q a 0)
    (rightFibrations_leftJoinExtensionsRelativeComparison _ _ _) d.normalize

theorem maps_of_contractible {X Z : SSet.{u}} [X.KanComplex] [Z.KanComplex] (f : X ⟶ Z)
    (hx : HasSimplicialHomotopyInverse (terminal.from X))
    (hz : HasSimplicialHomotopyInverse (terminal.from Z)) : HasSimplicialHomotopyInverse f := by
  have : (⊤_ SSet.{u}).KanComplex := by
    change HomotopicalAlgebra.Fibration (terminal.from (⊤_ SSet.{u}))
    rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
    infer_instance
  let F := toKanHomotopyCategory.{u}
  have : IsIso (F.map (terminal.from Z)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hz
  have : IsIso (F.map f ≫ F.map (terminal.from Z)) := by
    rw [← CategoryTheory.Functor.map_comp, show f ≫ terminal.from Z = terminal.from X from
      terminal.hom_ext _ _]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hx
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (IsIso.of_isIso_comp_right (F.map f) (F.map (terminal.from Z)))

/-- The two-triangle space is contractible exactly when the projection
to transports has the relative extension property. -/
theorem Input.trivial_iff [InnerFibration q] :
    HasSimplicialHomotopyInverse (terminal.from d.fillers) ↔
      trivialKanFibrations (pullback.snd (restrict q a 0) d.normalize) := by
  have ht := d.transports_trivial
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht ⊢
  have := d.kan_transports
  have := d.kan_fillers
  constructor
  · intro h
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
      (rightFibrations.pullback_snd _ _ (rightFibrations_leftJoinExtensionsRelativeComparison _ _ _))
      (maps_of_contractible _ h (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht))
  · intro h
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [show terminal.from d.fillers =
      pullback.snd (restrict q a 0) d.normalize ≫ terminal.from _ from terminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h ht

def PathTest (q : Y ⟶ Δ[1]) (a : Δ[1] ⟶ Y) : Prop :=
  ∀ d : Input q a, HasSimplicialHomotopyInverse (terminal.from d.fillers)

theorem pathTest_of_cartesian [InnerFibration q] (h : HigherToposTheory.IsCartesianEdge q a) :
    PathTest q a := by
  intro d
  apply d.trivial_iff.mpr
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.pullback_snd _ _ ((isCartesianEdge_iff_shared q a).mp h)

end RSTT.Grothendieck.HornLifts
