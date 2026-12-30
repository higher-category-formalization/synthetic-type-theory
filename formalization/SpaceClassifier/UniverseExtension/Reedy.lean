import UniverseExtension.Theorem
import ReedyModel.Dependent
import ReedyModel.Slice
import Classifier

/-! The extension theorem applied in the small Reedy model category. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {A B P : Double.{u}}

def extractIso {Q : BisimplicialSet.{u}} (q : Q ⟶ obj B) :
    CategoryTheory.Arrow.mk (map (extract q)) ≅ CategoryTheory.Arrow.mk q :=
  CategoryTheory.Arrow.isoMk (present Q) (CategoryTheory.Iso.refl _) (by ext x y z; rfl)

/-- Pullback squares in bisimplicial sets supply all seven fields of the
cross-universe classification format. -/
def classify_square (i : Hom A B) (p : Hom P A)
    {Q : BisimplicialSet.{u}} (q : Q ⟶ obj B) (k : obj P ⟶ Q)
    (sq : IsPullback (map p) k (map i) q) :
    Classification p (extract q) := by
  let b : Hom (dataOf Q) B := extract q
  let t : Hom P (dataOf Q) := raw
    (Functor.currying.counitIso.inv.app (diagram P) ≫ Functor.uncurry.map k)
  have pb (m n : ℕ) :=
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)).map_isPullback
      (((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋m⦌)).map_isPullback sq)
  have sol {m n : ℕ} (y : A.level m n) (z : (dataOf Q).level m n) (h : b.app z = i.app y) :
      ∃ x, p.app x = y ∧ t.app x = z :=
    (Types.isPullback_iff _ _ _ _ |>.mp (pb m n)).2.2 y z h.symm
  refine ⟨i,t,Hom.ext ?_,fun y z h => (sol y z h).choose,
    fun y z h => (sol y z h).choose_spec.1,fun y z h => (sol y z h).choose_spec.2,?_⟩
  · intro m n x
    exact ConcreteCategory.congr_hom (pb m n).w.symm x
  · intro m n x y hx hy
    exact (Types.isPullback_iff _ _ _ _ |>.mp (pb m n)).2.1 x y ⟨hx,hy⟩

/-- Any presentation of a generating horn inclusion is a trivial cofibration.
The argument only uses the right lifting characterization of Reedy fibrations. -/
theorem acyclic_horn {M : ModelCategory BisimplicialSet.{u}} (c : Compatible M)
    {m n : ℕ} {j : Fin (n+2)} {i : Hom A B} (e : Comparison (hornMap m n j) i) :
    trivialCofibrations BisimplicialSet.{u} (map i) := by
  rw [← fibrations_llp]
  intro U V b hb
  have hb' : Fibration (map (Split.down b)) :=
    (fibration_iff _).mpr (((fibrations _).arrow_mk_iso_iff (Split.arrowIso b)).mpr hb)
  apply (HasLiftingProperty.iff_of_arrow_iso_right (map i) (Split.arrowIso b)).mp
  exact (Split.lifting i _).mp (changeSource e _ (((hornTest _).mpr ((c.fib _).mp hb')) m n j))

/-- A family whose total space and base are at the same Lean level
extends over a horn in that level. -/
theorem extend_horn {m n : ℕ} {j : Fin (n+2)} {i : Hom A B}
    (e : Comparison (hornMap m n j) i)
    (p : Hom P A) (hp : HornTest p) :
    ∃ (Q : Double.{u}) (q : Hom Q B), HornTest q ∧ ∃ F : Classification p q, F.name = i := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  obtain ⟨_,_⟩ := (mem_trivialCofibrations_iff _).mp (acyclic_horn c e)
  have := (c.fib _).mpr ((hornTest _).mp hp)
  obtain ⟨Q,q,k,sq,hq⟩ := extend c.cof c.proper
    (fun _ _ m _ => bisimplicialSlicePullback_isLeftAdjoint m) (map i) (map p)
  refine ⟨dataOf Q, extract q, (hornTest _).mpr ((c.fib _).mp ?_), ⟨classify_square i p q k sq,rfl⟩⟩
  exact (fibration_iff _).mpr (((fibrations _).arrow_mk_iso_iff (extractIso q)).mpr
    ((fibration_iff _).mp hq))

end
end RSTT.Simplicial.UniverseExtension
