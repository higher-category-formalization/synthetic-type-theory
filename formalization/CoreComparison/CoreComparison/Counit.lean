import CoreComparison.Comparison

/-! Identify the actual map induced on cores by a counit, for any
groupoidal resolution whose counit is a weak equivalence on objects. -/
open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory
open RSTT.RezkComparison.GroupoidAxes RSTT.YonedaBridge
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

namespace RSTT.FlatComparison
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
variable {X Y Z : BisimplicialSet.{u}}
open RSTT.Simplicial.Transfer.Reedy RSTT.RezkComparison
local notation "W" => simplicialGeometricWeakEquivalences

theorem pre {A B C : SSet.{u}} {f g : B ⟶ C} (r : A ⟶ B)
    (e : Nonempty (SSet.Homotopy f g)) : Nonempty (SSet.Homotopy (r ≫ f) (r ≫ g)) := by
  obtain ⟨h⟩ := e
  refine ⟨⟨r ▷ Δ[1] ≫ h.h,?_,?_,?_⟩⟩
  · rw [SSet.ι₀_comp_assoc,h.h₀]; rfl
  · rw [SSet.ι₁_comp_assoc,h.h₁]; rfl
  · ext t x; exact x.1.property.elim

theorem congr_weak {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] {f g : A ⟶ B}
    (hf : W f) (h : Nonempty (SSet.Homotopy f g)) : W g := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan] at hf
  obtain ⟨t,l,r⟩ := hf
  refine simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨t,?_,?_⟩
  · exact (SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mp
      (((SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mpr (post t h)).symm.trans
        ((SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mpr l))
  · exact (SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mp
      (((SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mpr (pre t h)).symm.trans
        ((SSet.functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mpr r))

theorem cores (hx : IsCompleteSegalSpaceSpec X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : X ⟶ Y) (h : W (f.app (op ⦋0⦌))) : W (SSet.equivalenceCoreMap (rowZero.map f)) := by
  have : (Axes.objects X).KanComplex := hx.1.1.kanComplex_objZero
  have : (rowZero.obj Y).Quasicategory := hy.1.quasicategory_rowZero
  have : (SSet.equivalenceCoreFunctor.obj (rowZero.obj Y)).KanComplex :=
    kanComplex_equivalenceCore (rowZero.obj Y)
  have he := congr_weak (simplicialGeometricWeakEquivalences.comp_mem _ _ h (comparison_weak hy))
    (natural hx hy f)
  exact (square (f := comparison hx ≫ SSet.equivalenceCoreMap (rowZero.map f))
    (g := SSet.equivalenceCoreMap (rowZero.map f)) (i := comparison hx) (j := 𝟙 _)
    (Category.comp_id _).symm (comparison_weak hx) (simplicialGeometricWeakEquivalences.id_mem _)).mp he

theorem groupoidal {T : BisimplicialSet.{u}} (ht : IsTerminal T) {p : X ⟶ T}
    (h : IsReedyLeftFibration p) : GroupoidalCSS X := by
  have hr := (isReedyFibration_iff_isReedyFibrant_of_isTerminal ht p).mp h.1
  apply (Groupoidal.theorem1010 hr).mp
  exact (left_iff h.1 (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom
    (verticallyDiscrete.map endpoint) p ht)).mp h

def coreLift (hx : GroupoidalCSS X) (f : X ⟶ Y) :
    rowZero.obj X ⟶ SSet.equivalenceCoreFunctor.obj (rowZero.obj Y) :=
  let _ := horizontalKan hx
  SSet.Subcomplex.lift _ (SSet.range_le_equivalenceCore_of_kanComplex (rowZero.map f))

theorem coreLift_over (hx : GroupoidalCSS X) (f : X ⟶ Y) :
    coreLift hx f ≫ (SSet.equivalenceCore (rowZero.obj Y)).ι = rowZero.map f := by
  unfold coreLift; apply SSet.Subcomplex.lift_ι

theorem coreLift_weak (hx : GroupoidalCSS X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : X ⟶ Y) (h : W (f.app (op ⦋0⦌))) : W (coreLift hx f) := by
  let j := (SSet.equivalenceCore (rowZero.obj X)).ι
  have e : j ≫ coreLift hx (𝟙 X) = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.id_comp]
    unfold j; rw [coreLift_over,CategoryTheory.Functor.map_id,Category.comp_id]
  have : IsIso j :=
    ⟨coreLift hx (𝟙 X),e,(coreLift_over hx (𝟙 X)).trans (rowZero.map_id _)⟩
  have eq : j ≫ coreLift hx f = SSet.equivalenceCoreMap (rowZero.map f) ≫ 𝟙 _ := by
    apply (cancel_mono (SSet.equivalenceCore (rowZero.obj Y)).ι).mp
    rw [Category.comp_id, Category.assoc,coreLift_over,SSet.equivalenceCoreMap_ι]
  exact (square eq (simplicialGeometricWeakEquivalences.of_isIso j) (simplicialGeometricWeakEquivalences.id_mem _)).mp (cores hx.1 hy f h)

end
end RSTT.FlatComparison
