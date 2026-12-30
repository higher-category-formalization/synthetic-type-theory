import HornLifts.Preserving.Embedding
import HigherToposTheory.Chapter2.Bifibrations

/-! A diagonal section that fails the edge test. -/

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

namespace Interval

open SSet.HomotopyCategory (homMk)

variable (D S : SSet.{u})

private theorem identity_product : IsBifibration (𝟙 (D ⊗ S)) := by
  refine ⟨(isCartesianFibration_of_isIso _).innerFibration, ?_, ?_⟩
  all_goals
    intro n a f sq _
    exact CommSq.HasLift.mk' ⟨f, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩

theorem projection [D.Quasicategory] : IsCartesianFibration (snd D S) := by
  simpa only [Category.id_comp] using (identity_product D S).isCartesianFibration_snd

abbrev I := (Δ[1] : SSet.{u})

/-- The diagonal section is over the base, but it carries the generating
edge to a noncartesian edge. The free component has no inverse. -/
theorem diagonal :
    ¬ IsCartesianEdge (snd I.{u} I) (lift (𝟙 I) (𝟙 I)) := by
  intro h
  have k := (identity_product I.{u} I).isCartesianEdge_snd_iff (lift (𝟙 I) (𝟙 I))
  rw [Category.id_comp,Category.id_comp,lift_fst] at k
  let f := Edge.mk' (yonedaEquiv (𝟙 I.{u}))
  obtain ⟨a⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 (k.mp h)
  have s : a.inv.edge 0 = 1 :=
    (congrArg (fun z : I.{u} _⦋0⦌ => z 0) a.inv.src_eq).trans rfl
  have t : a.inv.edge 1 = 0 :=
    (congrArg (fun z : I.{u} _⦋0⦌ => z 0) a.inv.tgt_eq).trans rfl
  have le : a.inv.edge 0 ≤ a.inv.edge 1 := stdSimplex.monotone_apply a.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [s,t] at le
  exact absurd le (by decide)

abbrev source := isCartesianFibration_of_isIso (𝟙 I.{u})
abbrev target := projection I.{u} I

def diagonalSection : presentation source.{u} ⟶ presentation target :=
  arbitrary source target (lift_snd (𝟙 I) (𝟙 I))

attribute [local instance] sharpSliceOrdinaryEnrichment

def sectionVertex :
    ((show ambient I.{u} from presentation source) ⟶[SSet.{u+1}]
      (show ambient I from presentation target)) _⦋0⦌ :=
  ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} diagonalSection))

theorem raw_vertex : raw sectionVertex.{u} = diagonalSection := by
  unfold raw unpack sectionVertex
  dsimp only
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem fails : ¬ Carries _ _ sectionVertex.{u} := by
  intro h
  have p : Local (𝟙 I.{u}) (𝟙 I) := (local_cart source _).mpr (isCartesianEdge_of_isIso _ _)
  have e := h (𝟙 I) p
  rw [raw_vertex,Category.id_comp] at e
  exact diagonal ((local_cart target _).mp e)

def sectionEdge : CoherentNerveEdge (C := ambient I.{u})
    (presentation source) (presentation target) :=
  (coherentNerveEdgeEquiv _ _).symm sectionVertex

theorem not_allowed : ¬ Allowed sectionEdge.{u}.val := by
  intro h
  have k := h.2 (𝟙 _)
  rw [Category.id_comp] at k
  have t := k _ _ sectionEdge rfl
  rw [sectionEdge,Equiv.apply_symm_apply] at t
  exact fails t

/-- Both endpoints satisfy the object test. The ambient arrow misses
the non-full subcategory even though it joins these two objects. -/
theorem nonfull :
    ∃ (A D : ambient I.{u}) (e : CoherentNerveEdge A D),
      Vertical A ∧ Vertical D ∧
      ¬ ∃ g : Δ[1] ⟶ preserving I, g ≫ forgetToSlice I = e.val := by
  refine ⟨_,_,sectionEdge,presented source,presented target,?_⟩
  rintro ⟨g,h⟩
  exact not_allowed ((diagram_iff sectionEdge.val).mp
    ⟨g,h,fun y hy => (cancel_mono _).mp (hy.trans h.symm)⟩)

end Interval

end RSTT.Grothendieck.HornLifts.Diagrams
