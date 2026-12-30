import HornLifts.Preserving.Unrestricted
import HigherToposTheory.Chapter1.NerveEdgeLocalization
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices

/-! Vertices and composites in a simplicial nerve. -/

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
variable {C : SmallSimplicialCategory.{u}} {x y z : (simplicialNerveFunctor.obj C) _⦋0⦌}
abbrev forgetE (C : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} C

theorem edge_hom (R : ∀ p q : C, (p ⟶[SSet.{u}] q) _⦋0⦌ → Prop) (e : Edge x y) :
    NerveEdgeSatisfies R (SSet.yonedaEquiv.symm e.edge) ↔
      R _ _ (simplicialHomVertex (homOfNerveEdge (C := forgetE C) e)) := by
  rcases e with ⟨e,rfl,rfl⟩
  let f : CoherentNerveEdge (C := C) (e.obj coherentIntervalSource) (e.obj coherentIntervalTarget) :=
    ⟨SSet.yonedaEquiv.symm e,by
      rw [coherentNerveEdge_source,coherentNerveEdge_target,
      Equiv.apply_symm_apply]
      exact ⟨rfl,rfl⟩⟩
  refine (nerveEdgeSatisfies_iff (R := R) f).trans ?_
  rw [coherentNerveEdgeEquiv_apply]
  unfold homOfNerveEdge
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  unfold simplicialHomVertex
  simp only [f, Equiv.apply_symm_apply]
  simp only [coherentIntervalPathIso_hom,LeanFormalizations.Quasicategories.RightMappingComparison.homMap,
    eqToHom_refl,Category.comp_id,simplicialNerveEdgeHom,thickeningFunctorHom]
  apply iff_of_eq
  apply congrArg (R (e.obj coherentIntervalSource) (e.obj coherentIntervalTarget))
  apply congrArg (SSet.unitHomEquiv _)
  erw [Equiv.apply_symm_apply]
  congr 1
  apply (cancel_mono coherentIntervalPathIso.inv).mp
  exact Subsingleton.elim _ _

end

section
variable {C : SmallSimplicialCategory.{u}}
  {x y : (simplicialNerveFunctor.obj C) _⦋0⦌}

theorem product_vertex {P Q R : C}
    (f : (show forgetE C from P) ⟶ (show forgetE C from Q))
    (g : (show forgetE C from Q) ⟶ (show forgetE C from R)) :
    simplicialHomVertex (f ≫ g) =
      compVertex (C := C) (x := P) (y := Q) (z := R)
        (simplicialHomVertex f) (simplicialHomVertex g) := by
  unfold simplicialHomVertex
  rw [eHomEquiv_comp]
  rfl

abbrev asVertex (e : Edge x y) := simplicialHomVertex (homOfNerveEdge (C := forgetE C) e)

theorem inverse_triangle {e : Edge x y} {g : Edge y x}
    (h : Edge.CompStruct e g (Edge.id x)) :
    Nonempty (Edge (idVertex (C := C) (simplicialNerveVertexEquiv (forgetE C) x))
      (compVertex (C := C) (x := simplicialNerveVertexEquiv (forgetE C) x)
        (y := simplicialNerveVertexEquiv (forgetE C) y)
        (z := simplicialNerveVertexEquiv (forgetE C) x) (asVertex e) (asVertex g))) := by
  have h' := nonempty_edge_of_simplicialNerve_compStruct (C := forgetE C) h
  rw [homOfNerveEdge_id,product_vertex] at h'
  have he (P : forgetE C) : simplicialHomVertex (𝟙 P) = idVertex (C := C) P := by
    rw [simplicialHomVertex,eHomEquiv_id]
  rw [he] at h'
  exact h'

end

end RSTT.Grothendieck.HornLifts.Diagrams
