import TriangulatedModel.SmallReplacement
import TriangulatedModel.StablePaths
import TriangulatedModel.SmallMode

/-!
Independent clients for the closure properties. These use a common
universe for the small fibers and allow a larger base throughout.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated
open Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

#print axioms Universe.HasCode.sigma
#print axioms Universe.HasCode.pi
#print axioms Universe.HasCode.extension
#print axioms Universe.HasCode.stable_diagonal
#print axioms Universe.small_replacement
#print axioms Modal.flat_bounded
#print axioms Modal.op_bounded
#print axioms Modal.sharp_bounded

variable {D E B X : Cubes.{u+1}}

example (p : E ⟶ B) (q : D ⟶ E) (hp : HasCode p) (hq : HasCode q)
    (a b : X ⟶ Products.object p q)
    (w : a ≫ Products.display p q = b ≫ Products.display p q) :
    HasCode (q ≫ p) ∧ HasCode (Identity.over (Products.display p q) a b w) :=
  ⟨hp.sigma hq,(hp.pi hq).identity a b w⟩

/-- A display after flat has a classified injective replacement over
the unchanged flat context, including a trivial cofibration. -/
example (p : E ⟶ B) (hp : HasCode p) :
    ∃ (Y : Cubes.{u+1}) (q : Y ⟶ discrete.obj B) (j : discrete.obj E ⟶ Y)
      (a : discrete.obj B ⟶ U.{u}) (t : Y ⟶ Total.{u}),
      j ≫ q = discrete.map p ∧ IsPullback t q generic a ∧ trivialCofibrations _ j := by
  obtain ⟨sp,fp⟩ := (recognized _).mp hp
  have row : RowFib (discrete.map p) := fun _ => Rows.component _ fp (Opposite.op star)
  obtain ⟨Y,q,j,w,hq,fq,tj⟩ := small_replacement _ (Modal.flat_bounded p sp) row
  obtain ⟨a,t,s⟩ := classify q hq
  exact ⟨Y,q,j,a,t,w,s,tj⟩

/-- Path induction for the very pullback of the chosen factorization.
The endpoint base map is allowed to have arbitrary fibers. -/
example {Z : Cubes.{u+1}} {p : E ⟶ B} {d : D ⟶ X}
    {i : D ⟶ E} {j : X ⟶ B} {k : Z ⟶ Identity.Path p} {e : Z ⟶ pullback d d}
    (hp : HasCode p) (s : IsPullback i d p j)
    (t : IsPullback k e (Identity.eval p) (Identity.pairs s)) :
    HasCode e ∧ ∃ r : D ⟶ Z, r ≫ e = Identity.diagonal d ∧
      ∀ ⦃W : Cubes.{u+1}⦄ (q : W ⟶ Z), Fibration q → ∀ u : D ⟶ W, u ≫ q = r →
        ∃ g : Z ⟶ W, r ≫ g = u ∧ g ≫ q = 𝟙 _ := by
  obtain ⟨he,r,re,_,tr⟩ := hp.stable_diagonal s t
  refine ⟨he,r,re,?_⟩
  intro W q fq u uq
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ tr (mem_fibrations q)
  have sq : CommSq u r q (𝟙 _) := ⟨uq.trans (Category.comp_id _).symm⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

end RSTT.Triangulated
