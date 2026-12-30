import CubicalReflection.Injective

/-! Derived simplicial reflection. A horizontal simplex sees the Reedy
replacement itself. The right Kan extension is injectively fibrant. -/
open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {F : (I ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u})}
    {G : (J ⥤ SSet.{u}) ⥤ (I ⥤ SSet.{u})}
    {a : F ⊣ G} (h : IsQuillenAdjunction a)

include h in
theorem preserve_fib {A B : J ⥤ SSet.{u}} (p : A ⟶ B) [Fibration p] :
    Fibration (G.map p) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  exact (a.hasLiftingProperty_iff i p).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _ (h.map_trivialCofibration _ hi) (mem_fibrations p))

include h in
theorem preserve_fibrant (A : J ⥤ SSet.{u}) [IsFibrant A] : IsFibrant (G.obj A) := by
  let := a.isRightAdjoint
  have ht := terminalIsTerminal.isTerminalObj G _
  exact (isFibrant_iff_of_isTerminal (G.map (terminal.from A)) ht).mpr (preserve_fib h _)
end

theorem embed_fibration {Y Z : Simplices.{u}} {p : Y ⟶ Z} (h : IsReedyFibration p) :
    Fibration (embed.map p) := by
  have := (fib_iff p).mpr h
  exact preserve_fib inclusion_quillen p

theorem tiny_fibration {Y Z : Cubes.{u}} (p : Y ⟶ Z) [Fibration p] :
    Fibration (right.map p) := preserve_fib tiny_quillen p

theorem tiny_fibrant (Y : Cubes.{u}) [IsFibrant Y] :
    IsFibrant (right.obj Y) := preserve_fibrant tiny_quillen Y

theorem tiny_weak {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y)
    [WeakEquivalence f] : WeakEquivalence (right.map f) :=
  tiny_quillen.map_fibrant_weakEquivalence f

/-- An actual trivial cofibration, needed for prescribed witnesses. -/
structure Resolution (X : Cubes.{u}) where
  base : Simplices.{u}
  name : restrict.obj X ⟶ base
  mono : Mono name
  weak : WeakEquivalence name
  fib : IsFibrant base

namespace Resolution
variable {X : Cubes.{u}}
attribute [instance] mono weak fib

def choose (X : Cubes.{u}) : Resolution X :=
  let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from (restrict.obj X))
  ⟨d.Z, d.i, (cof_iff d.i).mp ((mem_trivialCofibrations_iff _).mp d.hi).1,
    ((mem_trivialCofibrations_iff _).mp d.hi).2,
    (isFibrant_iff _).mpr (by
      rw [Subsingleton.elim (terminal.from d.Z) d.p]
      exact (fibration_iff _).mpr d.hp)⟩

variable (R : Resolution X)

abbrev target : Cubes.{u} := embed.obj R.base

def unit : X ⟶ R.target := inclusion.homEquiv _ _ R.name

theorem triangle : restrict.map R.unit ≫ inclusion.counit.app R.base = R.name :=
  (inclusion.homEquiv _ _).symm_apply_apply R.name

theorem fibrant : IsFibrant R.target := preserve_fibrant inclusion_quillen R.base

theorem unit_formula : restrict.map R.unit = R.name ≫ inv (inclusion.counit.app R.base) :=
  (IsIso.eq_comp_inv _).2 R.triangle

theorem unit_mono : Mono (restrict.map R.unit) := by
  rw [R.unit_formula]
  infer_instance

theorem unit_weak : WeakEquivalence (restrict.map R.unit) := by
  rw [R.unit_formula]
  infer_instance

/-- A map on a fixed simplicial parameter has an extension against any
Reedy fibration. The equations are on the actual simplicial parameters. -/
theorem lift {E B : Simplices.{u}} {p : E ⟶ B} (h : IsReedyFibration p) :
    HasLiftingProperty (restrict.map R.unit) p := by
  have := (cof_iff _).mpr R.unit_mono
  have := R.unit_weak
  have := (fib_iff _).mpr h
  infer_instance

end Resolution
end
end TinyInterval.Derived
