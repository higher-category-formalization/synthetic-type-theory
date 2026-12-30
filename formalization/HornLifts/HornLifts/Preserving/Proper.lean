import HornLifts.Preserving.Unrestricted
import HornLifts.Preserving.Interval

/-! Bijective on objects but not surjective on arrows. -/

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

/-- The comparison bijects the vertices. -/
theorem wide_bijective (B : SSet.{u}) : Function.Bijective ((wide B).app (op ⦋0⦌)) := by
  refine ⟨(mono_iff_injective _).mp (inferInstance : Mono ((wide B).app _)),?_⟩
  intro x
  let p := coherentNerveVertexEquiv (unrestrictedCategory B) x
  let q : category B := ⟨p.1,p.2⟩
  let v := (coherentNerveVertexEquiv (category B)).symm q
  refine ⟨v,(mono_iff_injective _).mp (inferInstance : Mono ((fullInclusion B).app _)) ?_⟩
  change ((wide B ≫ fullInclusion B).app _) v = _
  rw [wide_eq]
  apply (coherentNerveVertexEquiv (ambient B)).injective
  unfold forgetToSlice fullInclusion
  rw [coherentNerveVertexEquiv_naturality,coherentNerveVertexEquiv_naturality]
  unfold v
  rw [Equiv.apply_symm_apply]
  rfl

namespace Interval

def allSectionEdge : CoherentNerveEdge (C := unrestrictedCategory I.{u})
    ⟨presentation source,presented source⟩ ⟨presentation target,presented target⟩ :=
  (coherentNerveEdgeEquiv _ _).symm ⟨sectionVertex,fun _ => trivial⟩

theorem allSectionEdge_eq : allSectionEdge.{u}.val ≫ fullInclusion I = sectionEdge.val := by
  have t : allSectionEdge.{u}.map (allMaps I).simplicialSubcategoryInclusion = sectionEdge := by
    apply (coherentNerveEdgeEquiv _ _).injective
    rw [coherentNerveEdgeEquiv_naturality,allSectionEdge,Equiv.apply_symm_apply]
    unfold sectionEdge
    erw [Equiv.apply_symm_apply]
    rfl
  exact congrArg Subtype.val t

/-- A strict failure of surjectivity on arrows between the same objects. -/
theorem proper : ¬ ∃ g : Δ[1] ⟶ preserving I.{u}, g ≫ wide I = allSectionEdge.val := by
  rintro ⟨g,hg⟩
  have h : g ≫ forgetToSlice I = sectionEdge.val := by
    rw [← wide_eq,← Category.assoc,hg,allSectionEdge_eq]
  exact not_allowed ((diagram_iff _).mp
    ⟨g,h,fun _ e => (cancel_mono _).mp (e.trans h.symm)⟩)

end Interval

end RSTT.Grothendieck.HornLifts.Diagrams
