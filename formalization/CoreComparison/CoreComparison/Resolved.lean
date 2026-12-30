import CoreComparison.Counit
import ReedyModal.Resolution

/-!
The counit of an actual flat replacement induces an equivalence of spaces
onto the core of the original quasicategory. The statement holds for any
extension of the presheaf counit across the replacement unit.
-/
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

open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Reedy
open DirectedUniverse.Modal DirectedUniverse.Modal.Resolved

namespace ResolvedCore
variable {A : Double.{u}} (R : Flat A)

theorem space : GroupoidalCSS (obj R.total) :=
  groupoidal terminalObj (constLeft R.weak (Flat.fibrant R))

theorem forget_zero (A : Double.{u}) :
    (map (OpenCodes.Geometry.forget A)).app (op ⦋0⦌) = 𝟙 (Axes.objects (obj A)) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
  intro x
  let i : Transfer.Arrow 0 0 := ⟨fun _ => 0,fun _ => Fin.le_refl _⟩
  have h : i = .id 0 := Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _
  change A.pull i (.id d.unop.len) x = x
  rw [h,A.id]

theorem objects {e : Double.Hom R.total A}
    (he : e.comp R.unit = OpenCodes.Geometry.forget A) :
    simplicialGeometricWeakEquivalences ((map e).app (op ⦋0⦌)) := by
  have h : (map R.unit).app (op ⦋0⦌) ≫ (map e).app (op ⦋0⦌) =
      𝟙 (Axes.objects (obj A)) :=
    (congrArg (fun t => (map t).app (op ⦋0⦌)) he).trans (forget_zero A)
  have hw : simplicialGeometricWeakEquivalences ((map R.unit).app (op ⦋0⦌)) :=
    R.weak (op ⦋0⦌)
  exact (square (f := 𝟙 (Axes.objects (obj A))) (j := 𝟙 _)
    (g := (map e).app (op ⦋0⦌)) (i := (map R.unit).app (op ⦋0⦌))
    (h.trans (Category.id_comp _).symm) hw (simplicialGeometricWeakEquivalences.id_mem _)).mp
    (simplicialGeometricWeakEquivalences.id_mem _)

theorem induced (h : IsCompleteSegalSpaceSpec (obj A)) {e : Double.Hom R.total A}
    (he : e.comp R.unit = OpenCodes.Geometry.forget A) :
    simplicialGeometricWeakEquivalences (coreLift (space R) (map e)) :=
  coreLift_weak (space R) h _ (objects R he)

theorem exists_counit (h : IsCompleteSegalSpaceSpec (obj A)) :
    ∃ (e : Double.Hom R.total A)
      (k : rowZero.obj (obj R.total) ⟶ SSet.equivalenceCoreFunctor.obj (rowZero.obj (obj A))),
      e.comp R.unit = OpenCodes.Geometry.forget A ∧
      k ≫ (SSet.equivalenceCore (rowZero.obj (obj A))).ι = rowZero.map (map e) ∧
      simplicialGeometricWeakEquivalences k := by
  obtain ⟨e,he⟩ := Flat.counit R ((isReedyFibration_iff_isReedyFibrant_of_isTerminal
    terminalObj (map (terminalMap A))).mpr h.1.1)
  exact ⟨e,coreLift (space R) (map e),he,coreLift_over _ _,induced R h he⟩

end ResolvedCore
end
end RSTT.FlatComparison
