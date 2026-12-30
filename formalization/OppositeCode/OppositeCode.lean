import Cocartesian
import HigherToposTheory.Chapter3.CatInfinityOppositeInvolution

/-!
# From a covariant diagram to the Cartesian code

The newer HCFP provides the opposite functor on Cat∞. It acts by
the objectwise opposite up to homotopy. First apply this functor,
then use the opposite of the resulting diagram as the Cartesian
classifying map. Reversing only the indexing simplicial set would
leave every category-valued fiber facing the wrong way.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Diagram

open Construction

variable {B T : SSet.{u+1}} (F : B ⟶ catInfinity.{u})

/-- Encode the opposites of the intended fibers. -/
def code : Code B :=
  opFunctor.map (F ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom

theorem code_natural (k : T ⟶ B) :
    code (k ≫ F) = opFunctor.map k ≫ code F := by
  simp only [code, Category.assoc, Functor.map_comp]

/-- The object encoded at the opposite vertex is the object picked
by the functor to Cat∞ followed by the opposite functor. -/
theorem vertex (x : B _⦋0⦌) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      ((code F).app (op ⦋0⦌) (opObjEquiv.symm x)) =
    op (catInfinity.vertexEquiv ((F ≫ catInfinityOpposite).app (op ⦋0⦌) x)) :=
  catInfinity.oppositeIso_vertex _

/-- Given an edge of F displayed as a functor f, the corresponding
edge before reversing the indexing simplicial set is homotopic to fᵒᵖ. -/
theorem edge (e : Δ[1] ⟶ B) {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1)
    (h : e ≫ F = ((catInfinity.edgeEquiv C D).symm f).val) :
    AreHomotopic (e ≫ F ≫ catInfinityOpposite)
      ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
        (opFunctor.map f)).val := by
  rw [← Category.assoc, h]
  exact areHomotopic_edge_catInfinityOpposite f

/-- Applying objectwise opposites a second time recovers the
original diagram up to a homotopy of diagrams. -/
theorem recover : AreHomotopic ((F ≫ catInfinityOpposite) ≫ catInfinityOpposite) F := by
  have h := catInfinityOpposite_comp_catInfinityOpposite.comp_left F
  simpa only [Category.assoc, Category.comp_id] using h

def grothendieck : total (code F) ⟶ B := projection (code F)

theorem isCocartesian : IsCocartesianFibration (grothendieck F) :=
  cocartesian (code F)

theorem localChoices : Coherent (grothendieck F) :=
  coherent (code F)

theorem classifier :
    IsCartesianClassifiedBy (opFunctor.map (grothendieck F)) (code F) :=
  classified (code F)

end RSTT.Grothendieck.Diagram
