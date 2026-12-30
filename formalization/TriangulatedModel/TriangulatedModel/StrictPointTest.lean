import TriangulatedModel.StrictCubeCriterion
import CubicalReflection.Exchange

/-!
# A fresh flat cube followed by ordinary interval coordinates

Transpose a section in the parameter with n added intervals
to a strict lift of the fresh flat variable. This is stronger
than individually lifting each horizontal cube. With mere
fibers both suffice for the evaluated modal test.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World.Closed
open MonoidalCategory


variable {X Y : Cubes.{u}} (n : ℕ)

abbrev coordinates (B : Cubes.{u}) := (tensorN n).obj B

abbrev fresh (X : Cubes.{u}) := discrete.obj ((Tiny.P n).obj X)

def evaluate (X : Cubes.{u}) : coordinates n (fresh n X) ⟶ X :=
  ((expN n).homEquiv _ _).symm (RSTT.Triangulated.counit.app _)

theorem uncurried (X : Cubes.{u}) :
    (expN n).homEquiv _ _ (evaluate n X) = RSTT.Triangulated.counit.app _ :=
  Equiv.apply_symm_apply _ _

variable (D : Family X)

abbrev testPoint := D.pull (evaluate n X)

def assemble (t : (testPoint n D).Value) : fresh n X ⟶ (Tiny.P n).obj D.total :=
  (expN n).homEquiv _ _ (D.pair (evaluate n X) t)

theorem lifting (t : (testPoint n D).Value) :
    assemble n D t ≫ (Tiny.P n).map D.projection = RSTT.Triangulated.counit.app _ := by
  rw [assemble,← Adjunction.homEquiv_naturality_right,D.pair_projection,uncurried]

theorem unpack {v : fresh n X ⟶ (Tiny.P n).obj D.total}
    (h : v ≫ (Tiny.P n).map D.projection = RSTT.Triangulated.counit.app _) :
    ∃ t : (testPoint n D).Value, assemble n D t = v := by
  let f := ((expN n).homEquiv _ _).symm v
  have e : f ≫ D.projection = evaluate n X := by
    apply ((expN n).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right,uncurried]
    exact (congrArg (· ≫ (Tiny.P n).map D.projection) (Equiv.apply_symm_apply _ v)).trans h
  let t : (testPoint n D).Value := ⟨f ≫ D.coord,by
    change (_ ≫ _) ≫ D.d.p = evaluate n X ≫ D.name
    rw [Category.assoc,D.square.w,← Category.assoc,e]⟩
  have u : D.pair (evaluate n X) t = f :=
    D.square.hom_ext (D.pair_coord _ _) ((D.pair_projection _ _).trans e.symm)
  exact ⟨t,by rw [assemble,u]; exact Equiv.apply_symm_apply _ _⟩

def assembleEquiv :
    (testPoint n D).Value ≃ {v : fresh n X ⟶ (Tiny.P n).obj D.total //
      v ≫ (Tiny.P n).map D.projection = RSTT.Triangulated.counit.app _} := by
  let a := fun t : (testPoint n D).Value => (⟨assemble n D t,lifting n D t⟩ :
    {v : fresh n X ⟶ (Tiny.P n).obj D.total //
      v ≫ (Tiny.P n).map D.projection = RSTT.Triangulated.counit.app _})
  refine Equiv.ofBijective a ⟨?_,?_⟩
  · intro t t' e
    have z : D.pair (evaluate n X) t = D.pair (evaluate n X) t' :=
      ((expN n).homEquiv _ _).injective (congrArg Subtype.val e)
    exact Subtype.ext ((D.pair_coord _ t).symm.trans
      ((congrArg (· ≫ D.coord) z).trans (D.pair_coord _ t')))
  · intro v
    obtain ⟨t,w⟩ := unpack n D v.2
    exact ⟨t,Subtype.ext w⟩

theorem on_vertices (t : (testPoint n D).Value) :
    Function.Surjective ((D.projection.app (op (Shape.cube n))).app (op ⦋0⦌)) := by
  have e : (assemble n D t).app (op star) ≫
      ((Tiny.P n).map D.projection).app (op star) = 𝟙 _ := by
    have h := NatTrans.congr_app (lifting n D t) (op star)
    rw [counit_app,terminal_point (collapse star) (𝟙 _),op_id,CategoryTheory.Functor.map_id] at h
    exact h
  rw [← point_cube]
  intro y
  exact ⟨((assemble n D t).app (op star)).app (op ⦋0⦌) y,
    ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) y⟩

def onCubes := ∀ n, Nonempty (testPoint n D).Value

theorem coordinates_of_value (t : D.Value) : onCubes D :=
  fun n => ⟨substitute t (evaluate n X)⟩

theorem coordinates_iff [IsFibrant X] (h : Mere D) :
    onCubes D ↔ covers D :=
  ⟨fun g => test_of_lifts D h fun n => on_vertices n D (g n).some,
    fun g => coordinates_of_value D (inhabit D g).some⟩

end World.Closed
end StrictFlat
end Context
end RSTT.Triangulated
