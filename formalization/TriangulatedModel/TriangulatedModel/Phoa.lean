import TriangulatedModel.TriangleNerve

/-!
# Phoa's principle in the cubical space model

A generalized endomap of the interval is a monotone map on a
shape with one extra interval coordinate. Its two endpoint sections
give its actual value in every degree and at every generalized argument.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace A2.Phoa
open MonoidalCategory CartesianMonoidalCategory

variable {X Y : Cubes.{u}}

def eval (f : X ⟶ power.obj interval) (i : X ⟶ interval) : X ⟶ interval :=
  lift (𝟙 _) i ≫ Power.uncurry f

theorem eval_pull (f : X ⟶ power.obj interval) (i : X ⟶ interval) (p : Y ⟶ X) :
    eval (p ≫ f) (p ≫ i) = p ≫ eval f i := rfl

def atBit (P : Shape) (f : Interval.Value.{u} P.next) (z : P.points) (b : Fin 2) : Fin 2 :=
  f.down (z,b)

theorem bit_le (P : Shape) (f : Interval.Value.{u} P.next) (z : P.points) :
    atBit P f z 0 ≤ atBit P f z 1 :=
  f.down.monotone (show ((z, (0 : Fin 2)) : P.next.points) ≤ (z, (1 : Fin 2)) from
    ⟨le_rfl,by exact (by decide : (0 : Fin 2) ≤ 1)⟩)

theorem bits (P : Shape) (f : Interval.Value.{u} P.next) (z : P.points) (b : Fin 2) :
    atBit P f z b = atBit P f z 0 ⊔ (atBit P f z 1 ⊓ b) := by
  have h := bit_le P f z
  rcases (show b = 0 ∨ b = 1 from by omega) with rfl|rfl
  · exact (show ∀ a c : Fin 2, a = a ⊔ (c ⊓ 0) from by decide) _ _
  · exact (show ∀ a c : Fin 2, a ≤ c → c = a ⊔ (c ⊓ 1) from by decide) _ _ h

theorem normal (f : X ⟶ power.obj interval) (i : X ⟶ interval) :
    eval f i = join (eval f (lo X)) (meet (eval f (hi X)) i) := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact bits P.unop ((f.app P).app d x) z ((read i P d x).down z)

theorem at_top (f : X ⟶ power.obj interval) :
    meet (eval f (lo X)) (eval f (hi X)) = eval f (lo X) := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact (inf_eq_left (α := Fin 2)).mpr (bit_le P.unop ((f.app P).app d x) z)

theorem ext {f g : X ⟶ power.obj interval}
    (a : eval f (lo X) = eval g (lo X)) (b : eval f (hi X) = eval g (hi X)) : f = g := by
  let p : X ⊗ interval ⟶ X := fst _ _
  let i : X ⊗ interval ⟶ interval := snd _ _
  have one (f : X ⟶ power.obj interval) : Power.uncurry f = eval (p ≫ f) i := rfl
  have n (f : X ⟶ power.obj interval) : Power.uncurry f =
      join (p ≫ eval f (lo X)) (meet (p ≫ eval f (hi X)) i) :=
    (one f).trans (normal _ _)
  exact (Power.curry_uncurry f).symm.trans
    ((congrArg Power.curry ((n f).trans (by rw [a,b,← n]))).trans (Power.curry_uncurry g))

end A2.Phoa
end RSTT.Triangulated.Context
