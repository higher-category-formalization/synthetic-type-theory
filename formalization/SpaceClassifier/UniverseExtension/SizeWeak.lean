import UniverseExtension.ReedyEquivalence
import HigherToposTheory.Chapter1.GeometricRealizationUniverse

/-! Weak equivalences across Lean universe levels. -/
open CategoryTheory Opposite HomotopicalAlgebra
open HigherToposTheory LeanFormalizations.CompleteSegalSpaces
open scoped SSet.modelCategoryQuillen Simplicial
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Transfer.Reedy
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Y : Double.{u}} {Z W : Double.{max u v}}

def stageIso (e : Double.Equiv X Z) (m : SimplexCategoryᵒᵖ) :
    SSet.uliftFunctor.{v,u}.obj ((obj X).obj m) ≅ (obj Z).obj m where
  hom := { app := fun _ => TypeCat.ofHom (fun x => e.hom.app x.down)
           naturality := by
             intro i j f
             ext x
             exact e.hom.nat (.id _) (read f.unop) x.down }
  inv := { app := fun _ => TypeCat.ofHom (fun x => ULift.up (e.inv.app x))
           naturality := by
             intro i j f
             ext x
             exact congrArg ULift.up (e.inv.nat (.id _) (read f.unop) x) }
  hom_inv_id := by ext i x; exact congrArg ULift.up (e.left x.down)
  inv_hom_id := by ext i x; exact e.right x

/-- Transport across isomorphisms after changing the Lean universe. -/
theorem weak_size {p : Hom X Y} {q : Hom Z W} (e : Comparison p q) :
    Weak p ↔ Weak q := by
  change (∀ m, simplicialGeometricWeakEquivalences ((map p).app m)) ↔
    (∀ m, simplicialGeometricWeakEquivalences ((map q).app m))
  apply forall_congr'
  intro m
  let k : CategoryTheory.Arrow.mk (SSet.uliftFunctor.{v,u}.map ((map p).app m)) ≅
      CategoryTheory.Arrow.mk ((map q).app m) :=
    CategoryTheory.Arrow.isoMk (stageIso e.source m) (stageIso e.target m)
      (by ext i x; exact (e.comm x.down).symm)
  exact (simplicialGeometricWeakEquivalences_ulift_iff.{u,v} _).symm.trans
    (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff k)

end
end RSTT.Simplicial.UniverseExtension
