import TriangulatedModel.Reversal
import CubicalReflection.Power

/-!
# The represented interval

The distributive lattice structure is defined in each shape, is strictly
preserved by restriction and has distinct endpoints at all stages.
Flattening gives the ordinary Boolean endpoints as a simplicial isomorphism.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace Interval

abbrev Value (P : Shape) := ULift.{u} (P.points →o Fin 2)

instance (P : Shape) : DistribLattice (Value.{u} P) where
  le_sup_inf x y z := fun i =>
    le_sup_inf (x := x.down i) (y := y.down i) (z := z.down i)

variable {P Q : Shape}

/-- The restriction of interval values is a bounded lattice map. -/
def reindex (g : Q ⟶ P) : BoundedLatticeHom (Value.{u} P) (Value.{u} Q) where
  toFun a := ⟨a.down.comp g⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

theorem restrict_eq (g : Q ⟶ P) (d : SimplexCategoryᵒᵖ) (a : Value.{u} P) :
    (interval.map g.op).app d a = reindex g a := rfl

def origin (P : Shape) : P.points := by
  induction P with
  | chain d => exact (0 : Fin (d.len + 1))
  | next P ih => exact (ih, (0 : Fin 2))

theorem distinct (P : Shape) : (⊥ : Value.{u} P) ≠ ⊤ := by
  intro h
  have k := congrArg (fun a : Value.{u} P => a.down (origin P)) h
  exact (by decide : (0 : Fin 2) ≠ 1) k

def endAt (P : Shape) (b : Bool) : Value.{u} P := if b then ⊤ else ⊥

def ends : ULift.{u} Bool ≃ Value.{u} star where
  toFun b := endAt star b.down
  invFun a := ⟨decide (a.down (0 : Fin 1) = 1)⟩
  left_inv b := by rcases b with ⟨_ | _⟩ <;> rfl
  right_inv a := by
    apply ULift.ext
    apply OrderHom.ext
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    change (endAt star (decide (a.down (0 : Fin 1) = 1))).down (0 : Fin 1) = _
    rcases (show a.down (0 : Fin 1) = (0 : Fin 2) ∨ a.down (0 : Fin 1) = 1 from by omega) with h|h <;>
      rw [h] <;> rfl

abbrev boolSet : SSet.{u} := (Functor.const _).obj (ULift.{u} Bool)

def boolToInterval : constant.obj boolSet.{u} ⟶ interval where
  app P :=
    { app := fun _ => ↾fun b => endAt P.unop b.down
      naturality := by intros; rfl }
  naturality := by
    intro P Q f
    ext d b
    rcases b with ⟨_ | _⟩ <;> rfl

/-- LICS Axiom 4 for the map given by the two specified endpoints. -/
def flatEndpoints : discrete.obj (constant.obj boolSet.{u}) ≅ discrete.obj interval where
  hom := discrete.map boolToInterval
  inv := constant.map
    { app := fun _ => ↾ends.symm
      naturality := by intros; rfl }
  hom_inv_id := by
    ext P d b
    exact ends.symm_apply_apply b
  inv_hom_id := by
    ext P d b
    exact ends.apply_symm_apply b

def reverseValue (P : Shape) (v : Value.{u} P) : Value.{u} P := ⟨dual (P := P) (Q := Shape.interval) v.down⟩

def complementIso : opposite.obj interval.{u} ≅ interval where
  hom :=
    { app := fun P =>
        { app := fun _ => ↾(reverseValue P.unop)
          naturality := by intros; rfl }
      naturality := by
        intro P Q i
        ext d v
        apply ULift.ext
        change dual (dual i.unop ≫ v.down) = i.unop ≫ dual v.down
        exact (reverse.map_comp (dual i.unop) v.down).trans
          (congrArg (· ≫ dual v.down) (dual_dual i.unop)) }
  inv :=
    { app := fun P =>
        { app := fun _ => ↾(reverseValue P.unop)
          naturality := by intros; rfl }
      naturality := by
        intro P Q i
        ext d v
        apply ULift.ext
        exact reverse.map_comp i.unop v.down }
  hom_inv_id := by
    ext P d v
    exact ULift.ext (dual_dual v.down)
  inv_hom_id := by
    ext P d v
    exact ULift.ext (dual_dual v.down)

theorem reverse_bot (P : Shape) : reverseValue P (⊥ : Value.{u} P) = ⊤ := rfl
theorem reverse_top (P : Shape) : reverseValue P (⊤ : Value.{u} P) = ⊥ := rfl

end Interval
end RSTT.Triangulated
