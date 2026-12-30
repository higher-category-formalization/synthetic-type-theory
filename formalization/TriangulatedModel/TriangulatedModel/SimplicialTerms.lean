import TriangulatedModel.FamilySubstituted

/-!
# Simpliciality and reflection in the split model

A proof is a term of the product of internal equivalence types,
instantiated at the name of the family. Substitutions change only
the name. Both operations preserve the bound on the display.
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

namespace Display

def isSimp (D : Display.{u}) : Display.{u} :=
  ⟨_,_,Simplicial.Family.proof D.p,Simplicial.Family.fibration D.p⟩

def reflection (D : Display.{u}) : Display.{u} :=
  ⟨_,_,(Reflect.family D.p).hom,Reflect.relative D.p⟩

theorem Bounded.isSimp {D : Display.{u+1}} (h : D.Bounded) :
    D.isSimp.Bounded := Simplicial.Family.small h

theorem Bounded.reflection {D : Display.{u+1}} (h : D.Bounded) :
    D.reflection.Bounded :=
  ((Universe.recognized _).mp (Reflect.family_code
    ((Universe.recognized _).mpr ⟨h,D.fib⟩))).1

def reflected (D : Display.{u}) : D.V ⟶ D.reflection.isSimp.E :=
  ((Simplicial.Family.internal D.reflection.p).mpr (Reflect.local_family D.p)).choose

theorem reflected_over (D : Display.{u}) :
    D.reflected ≫ D.reflection.isSimp.p = 𝟙 _ :=
  ((Simplicial.Family.internal D.reflection.p).mpr (Reflect.local_family D.p)).choose_spec

end Display

namespace Family
variable {Γ Δ : Cubes.{u}} (A : Family Γ)

def isSimp : Family Γ := ⟨A.d.isSimp,A.name⟩
def reflection : Family Γ := ⟨A.d.reflection,A.name⟩

theorem isSimp_pull (f : Δ ⟶ Γ) : (A.pull f).isSimp = A.isSimp.pull f := rfl
theorem reflection_pull (f : Δ ⟶ Γ) : (A.pull f).reflection = A.reflection.pull f := rfl

theorem isSimp_iff : Nonempty A.isSimp.Value ↔ Reflect.Local A.projection :=
  nonempty_subtype.trans (Simplicial.Family.substituted A.square)

theorem isSimp_contractible (h : A.isSimp.Value) : trivialFibrations _ A.isSimp.projection :=
  Simplicial.Family.proof_contractible A.square (A.isSimp_iff.mp ⟨h⟩)

def reflected : A.reflection.isSimp.Value :=
  ⟨A.name ≫ A.d.reflected,(Category.assoc _ _ _).trans
    ((congrArg (A.name ≫ ·) A.d.reflected_over).trans (Category.comp_id _))⟩

theorem reflected_pull (f : Δ ⟶ Γ) :
    (A.pull f).reflected = substitute A.reflected f :=
  Subtype.ext (Category.assoc _ _ _)

def introduce (a : A.Value) : A.reflection.Value :=
  ⟨a.val ≫ (Reflect.unit A.d.p).left,(Category.assoc _ _ _).trans
    ((congrArg (a.val ≫ ·) (Reflect.unit_first A.d.p)).trans a.2)⟩

theorem introduce_pull (a : A.Value) (f : Δ ⟶ Γ) :
    (A.pull f).introduce (substitute a f) = substitute (A.introduce a) f :=
  Subtype.ext (Category.assoc _ _ _)

abbrev insertion : A.total ⟶ A.reflection.total :=
  ((Universe.Split.act (Reflect.unit A.d.p)).app (Over.mk A.name)).left

@[reassoc] theorem insertion_projection : A.insertion ≫ A.reflection.projection = A.projection :=
  Universe.Split.act_first _ _

@[reassoc] theorem insertion_coord :
    A.insertion ≫ A.reflection.coord = A.coord ≫ (Reflect.unit A.d.p).left :=
  Universe.Split.act_second _ _

theorem insertion_pull (f : Δ ⟶ Γ) :
    (A.pull f).insertion ≫ A.reflection.lift f = A.lift f ≫ A.insertion := by
  apply A.reflection.square.hom_ext
  · rw [Category.assoc,lift_coord,Category.assoc,insertion_coord,lift_coord_assoc]
    exact (A.pull f).insertion_coord
  · rw [Category.assoc,lift_projection,Category.assoc,insertion_projection,lift_projection]
    exact (A.pull f).insertion_projection_assoc f

theorem insertion_graph (a : A.Value) :
    A.graph a ≫ A.insertion = A.reflection.graph (A.introduce a) := by
  apply A.reflection.square.hom_ext
  · rw [Category.assoc,insertion_coord,graph_coord_assoc,graph_coord]
    rfl
  · rw [Category.assoc,insertion_projection,graph_projection,graph_projection]

theorem insertion_iso : IsIso (restrict.map A.insertion) := by
  have := Reflect.relative_unit_iso A.d.p
  exact ((Universe.Split.act_square (Reflect.unit A.d.p) (Over.mk A.name)).map
    restrict).isIso_snd_of_isIso

theorem insertion_iff :
    Nonempty A.isSimp.Value ↔ WeakEquivalence A.insertion :=
  A.isSimp_iff.trans (Reflect.local_iff A.square)

end Family
end Context
end RSTT.Triangulated
