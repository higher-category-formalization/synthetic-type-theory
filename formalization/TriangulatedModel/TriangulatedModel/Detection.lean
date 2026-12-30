import TriangulatedModel.Cohesion
import CubicalReflection.Transpose

/-!
# Cube detection, discreteness, and stability on simplices

All equivalences below are weak equivalences in the stated injective
and Kan–Quillen models. Checking a cube compares all vertical simplices.
The indexing category has extra shapes, each a retract of a cube.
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

variable {X Y : Cubes.{u}}

theorem cube_detection (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ n, WeakEquivalence (f.app (op (Shape.cube n))) := by
  rw [weak_iff]
  refine ⟨fun h n => h _, ?_⟩
  intro h P
  obtain ⟨n,s,r,e⟩ := Shape.retract P.unop
  have inv (A : Cubes.{u}) : A.map r.op ≫ A.map s.op = 𝟙 (A.obj P) := by
    rw [← A.map_comp, ← op_comp, e]
    exact A.map_id _
  let k : RetractArrow (f.app P) (f.app (op (Shape.cube n))) :=
    { i := Arrow.homMk (X.map r.op) (Y.map r.op) (f.naturality r.op)
      r := Arrow.homMk (X.map s.op) (Y.map s.op) (f.naturality s.op)
      retract := by
        ext : 1
        · exact inv X
        · exact inv Y }
  rw [weakEquivalence_iff]
  exact (weakEquivalences SSet).of_retract k ((weakEquivalence_iff _).mp (h n))

theorem flat_weak (f : X ⟶ Y) :
    WeakEquivalence (discrete.map f) ↔ WeakEquivalence (point.map f) := by
  rw [weak_iff]
  exact ⟨fun h => h (op star), fun h _ => h⟩

theorem point_cube (n : ℕ) : (extendN n).obj star = Shape.cube n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Shape.next ih

/-- LICS Axiom 6. The powers here are exponentials by the successive
horizontal interval factors. Both sides of each test are discrete. -/
theorem separate (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ n, WeakEquivalence (discrete.map ((Tiny.P n).map f)) := by
  rw [cube_detection]
  apply forall_congr'
  intro n
  rw [flat_weak]
  change _ ↔ WeakEquivalence (f.app (op ((extendN n).obj star)))
  rw [point_cube]

/-- The map assigning the constant interval to each point. -/
def constI (X : Cubes.{u}) : X ⟶ power.obj X where
  app P := X.map (Shape.drop P.unop).op
  naturality := by
    intro P Q i
    change _ = _ ≫ X.map (Shape.extend.map i.unop).op
    rw [← X.map_comp, ← X.map_comp]
    rfl

theorem collapse_eq (P : Shape) :
    (collapse P).op ≫ (Shape.drop P).op = (collapse P.next).op := rfl

/-- LICS Axiom 5, in both directions. No comparison on connected
components alone suffices in this argument. -/
theorem discrete_iff (X : Cubes.{u}) :
    WeakEquivalence (counit.app X) ↔ WeakEquivalence (constI X) := by
  constructor
  · intro h
    rw [weak_iff] at h ⊢
    intro P
    have a : WeakEquivalence (X.map (collapse P.unop).op) := by
      rw [← counit_app]; exact h _
    have b : WeakEquivalence (X.map (collapse P.unop.next).op) := by
      rw [← counit_app]; exact h _
    exact weakEquivalence_of_precomp_of_fac
      ((X.map_comp (collapse P.unop).op (Shape.drop P.unop).op).symm.trans
        (congrArg X.map (collapse_eq P.unop)))
  · intro h
    rw [cube_detection] at h ⊢
    intro n
    rw [counit_app]
    induction n with
    | zero =>
      have e : (collapse (Shape.cube 0)).op = 𝟙 (op star) :=
        congrArg Quiver.Hom.op (terminal_point _ (𝟙 _))
      rw [e, X.map_id]
      change WeakEquivalence (𝟙 (X.obj (op star)))
      infer_instance
    | succ n ih =>
      change WeakEquivalence (X.map (collapse (Shape.cube n).next).op)
      rw [← collapse_eq, X.map_comp]
      have b : WeakEquivalence (X.map (Shape.drop (Shape.cube n)).op) := h n
      infer_instance

/-- The complete vertical space of maps out of a simplex. -/
abbrev simplexMaps (n : ℕ) : Cubes.{u} ⥤ SSet.{u} :=
  (evaluation _ _).obj (op (Shape.chain ⦋n⦌))

/-- LICS Axiom 7, with an arbitrary Reedy resolution. -/
theorem simplex_stability (R : Resolution X) (n : ℕ) :
    WeakEquivalence ((simplexMaps n).map R.unit) :=
  (weak_iff _).mp R.unit_weak (op ⦋n⦌)

end RSTT.Triangulated
