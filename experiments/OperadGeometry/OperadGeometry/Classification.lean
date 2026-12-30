import OperadGeometry.Decode
import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification

/-!
# Classification of nerves of strict Grothendieck constructions

Transport HCFP's relative nerve classification through an actual isomorphism
over the base, including the markings used in the classification statement.
-/

namespace RSTT.OperadGeometry

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.RelativeNerve
open scoped _root_.Simplicial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

universe u
variable {C : Type u} [SmallCategory C] {F : C ⥤ Cat.{u,u}}

open CategoryTheory.Limits

namespace OverIso

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (i : X ≅ Y) (h : i.hom ≫ q = p)
include h

theorem inverse : i.inv ≫ p = q := by rw [← h, Iso.inv_hom_id_assoc]

theorem square : IsPullback i.hom p q (𝟙 S) :=
  IsPullback.of_horiz_isIso (show CommSq i.hom p q (𝟙 S) from ⟨by simpa using h⟩)

theorem cocartesian (e : Δ[1] ⟶ X) :
    IsCocartesianEdge p e ↔ IsCocartesianEdge q (e ≫ i.hom) := by
  refine ⟨fun he => ?_, isCocartesianEdge_of_isPullback (square i h) _⟩
  apply isCocartesianEdge_of_isPullback (square i.symm (inverse i h))
  simpa using he

theorem fibration (hq : IsCocartesianFibration q) : IsCocartesianFibration p :=
  isCartesianFibration_of_isPullback
    (square (SSet.opFunctor.mapIso i) (by
      change SSet.opFunctor.map i.hom ≫ SSet.opFunctor.map q = SSet.opFunctor.map p
      rw [← CategoryTheory.Functor.map_comp, h])) hq

def marked (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    MarkedSSet.natural p hp ≅ MarkedSSet.natural q hq where
  hom := ⟨i.hom, fun {e} he => by
    apply isCartesianEdge_of_isPullback (square i.symm (inverse i h))
    change IsCartesianEdge p ((e ≫ i.hom) ≫ i.inv)
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  inv := ⟨i.inv, fun {e} he => by
    apply isCartesianEdge_of_isPullback (square i h)
    change IsCartesianEdge q ((e ≫ i.inv) ≫ i.hom)
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  hom_inv_id := MarkedSSet.Hom.ext i.hom_inv_id
  inv_hom_id := MarkedSSet.Hom.ext i.inv_hom_id

omit h in
/-- Transport the classification, including the marked Cartesian equivalence. -/
theorem classified {X Y S : SSet.{u + 1}} {p : X ⟶ S} {q : Y ⟶ S}
    (i : X ≅ Y) (h : i.hom ≫ q = p) {b : S ⟶ ambientOppositeCatInfinity.{u}}
    (hq : IsCartesianClassifiedBy q b) : IsCartesianClassifiedBy p b := by
  obtain ⟨hq,e,he⟩ := hq
  have hp := isCartesianFibration_of_isPullback (square i h) hq
  let v : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ≅
      MarkedSSetOver.mk (MarkedSSet.natural q hq) q :=
    Over.isoMk (marked i h hp hq) (MarkedSSet.Hom.ext h)
  exact ⟨hp, v.hom ≫ e, (MarkedSSet.cartesianEquivalences S).comp_mem _ _
    (MarkedSSet.isCartesianEquivalence_of_isIso v.hom) he⟩

end OverIso

variable (F : C ⥤ Cat.{u,u})

theorem quasi (c : C) : ((F ⋙ nerveFunctor).obj c).Quasicategory := by
  change (nerve (F.obj c)).Quasicategory
  infer_instance

theorem cocartesian : IsCocartesianFibration (nerveMap (Grothendieck.forget F)) :=
  OverIso.fibration (comparison F) (comparison_over F)
    (relativeNerve_quasicategoryDiagram _ (quasi F)).1

theorem edge_test (e : Δ[1] ⟶ nerve (Grothendieck F)) :
    IsCocartesianEdge (nerveMap (Grothendieck.forget F)) e ↔
      IsEquivalenceInTarget (e ≫ (comparison F).hom) :=
  (OverIso.cocartesian (comparison F) (comparison_over F) e).trans
    ((relativeNerve_quasicategoryDiagram _ (quasi F)).2.1 _)

/-- HTT 3.2.5.21(3), using the opposite of the objectwise opposite diagram. -/
theorem classified : IsCartesianClassifiedBy
    (SSet.opFunctor.map
      (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Grothendieck.forget F))))
    (strictQuasicategoryDiagramOppositeNerve (F ⋙ nerveFunctor) (quasi F)) := by
  apply OverIso.classified
    (SSet.opFunctor.mapIso (SSet.uliftFunctor.{u + 1, u}.mapIso (comparison F)))
    _ (relativeNerve_quasicategoryDiagram _ (quasi F)).2.2
  simp only [CategoryTheory.Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp,
    comparison_over]

end
end RSTT.OperadGeometry
