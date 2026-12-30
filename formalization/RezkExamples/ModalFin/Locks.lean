import ModalFin.Components
import ModalFin.Full

/-!
# A word fragment of the modal substitution algebra

Two generators act through their left adjoints on contexts. A cell
from μ to ν gives a substitution **from** the ν-lock **to** the μ-lock.
The left adjoint of flat here uses the ordinary horizontal component
quotient. The tests concern presheaf substitutions before fibrancy.
-/
namespace ModalFin
open Ctx

universe u

structure Action where
  obj : Ctx.{u} → Ctx.{u}
  map : {X Y : Ctx.{u}} → Sub X Y → Sub (obj X) (obj Y)
  map_id : ∀ X, map (identity X) = identity (obj X)
  map_seq : ∀ {X Y Z} (f : Sub X Y) (g : Sub Y Z),
    map (f.thenSub g) = (map f).thenSub (map g)

namespace Action

def one : Action.{u} := ⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

def seq (F G : Action.{u}) : Action.{u} where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_seq f g := by rw [F.map_seq, G.map_seq]

def components : Action.{u} :=
  ⟨shape, Sub.shapeMap, shapeMap_id, shapeMap_comp⟩
def vertices : Action.{u} :=
  ⟨flat, Sub.flatMap, fun _ => rfl, fun _ _ => rfl⟩
def codiscrete : Action.{u} :=
  ⟨sharp, Sub.sharpMap, fun _ => rfl, fun _ _ => rfl⟩

end Action

inductive Mode where
  | one | b | s
  | seq (μ ν : Mode)

namespace Mode

def lock : Mode → Action.{u}
  | .one => .one
  | .b => .components
  | .s => .vertices
  | .seq μ ν => μ.lock.seq ν.lock

def modal : Mode → Action.{u}
  | .one => .one
  | .b => .vertices
  | .s => .codiscrete
  | .seq μ ν => ν.modal.seq μ.modal

/-- Closed targets and arbitrary source contexts. -/
def transpose : (μ : Mode) → (X Y : Ctx.{u}) →
    Iso (Sub (μ.lock.obj X) Y) (Sub X (μ.modal.obj Y))
  | .one, X, Y => Iso.refl (Sub X Y)
  | .b, X, Y => shapeFlat X Y
  | .s, X, Y => flatSharp X Y
  | .seq μ ν, X, Y =>
    (ν.transpose (μ.lock.obj X) Y).thenIso (μ.transpose X (ν.modal.obj Y))

/-- Substitution under a lock before abstraction agrees with ordinary
substitution in the modal term afterwards. -/
theorem transpose_pull (μ : Mode) {X Y Z : Ctx.{u}} (f : Sub X Y)
    (t : Sub (μ.lock.obj Y) Z) :
    (μ.transpose X Z).toFun ((μ.lock.map f).thenSub t) =
      f.thenSub ((μ.transpose Y Z).toFun t) := by
  induction μ generalizing X Y Z with
  | one => rfl
  | b =>
    apply Sub.ext; intro i x
    change t.app i.zero (Components.classOf i.zero (f.app _ (X.res _ x))) =
      t.app i.zero (Components.classOf i.zero (Y.res _ (f.app _ x)))
    rw [f.natural]
  | s => exact close_pull f t
  | seq μ ν ih jh =>
    change Sub (ν.lock.obj (μ.lock.obj Y)) Z at t
    change (μ.transpose X (ν.modal.obj Z)).toFun
      ((ν.transpose (μ.lock.obj X) Z).toFun ((ν.lock.map (μ.lock.map f)).thenSub t)) = _
    rw [jh, ih]
    rfl

theorem transpose_post (μ : Mode) {X Y Z : Ctx.{u}}
    (t : Sub (μ.lock.obj X) Y) (g : Sub Y Z) :
    (μ.transpose X Z).toFun (t.thenSub g) =
      ((μ.transpose X Y).toFun t).thenSub (μ.modal.map g) := by
  induction μ generalizing X Y Z with
  | one => rfl
  | b => rfl
  | s => exact close_post t g
  | seq μ ν ih jh =>
    change Sub (ν.lock.obj (μ.lock.obj X)) Y at t
    change (μ.transpose X (ν.modal.obj Z)).toFun
      ((ν.transpose (μ.lock.obj X) Z).toFun (t.thenSub g)) = _
    rw [jh, ih]
    rfl

inductive Cell : Mode → Mode → Type where
  | refl (μ) : Cell μ μ
  | counit : Cell .b .one
  | unit : Cell .one .s
  | vertical {μ ν ρ} : Cell μ ν → Cell ν ρ → Cell μ ρ
  | horizontal {μ μ' ν ν'} : Cell μ μ' → Cell ν ν' → Cell (.seq μ ν) (.seq μ' ν')

namespace Cell

variable {μ ν ρ μ' ν' ρ' : Mode}

def key : {μ ν : Mode} → Cell μ ν → (X : Ctx.{u}) → Sub (ν.lock.obj X) (μ.lock.obj X)
  | _, _, .refl _, _ => identity _
  | _, _, .counit, X => X.unit
  | _, _, .unit, X => X.eps
  | _, _, .vertical a bc, X => (bc.key X).thenSub (a.key X)
  | _, _, @horizontal μ μ' ν ν' a bc, X =>
    (ν'.lock.map (a.key X)).thenSub (bc.key (μ.lock.obj X))

theorem key_natural (a : Cell μ ν) {X Y : Ctx.{u}} (f : Sub X Y) :
    (ν.lock.map f).thenSub (a.key Y) = (a.key X).thenSub (μ.lock.map f) := by
  induction a generalizing X Y with
  | refl => rfl
  | counit => exact (unit_natural f).symm
  | unit => exact (eps_natural f).symm
  | vertical a b ih jh =>
    rw [key, key, ← Sub.assoc, jh, Sub.assoc, ih, Sub.assoc]
  | @horizontal μ μ' ν ν' a b ih jh =>
    change (ν'.lock.map (μ'.lock.map f)).thenSub
      ((ν'.lock.map (a.key Y)).thenSub (b.key _)) =
      ((ν'.lock.map (a.key X)).thenSub (b.key _)).thenSub (ν.lock.map (μ.lock.map f))
    rw [← Sub.assoc, ← ν'.lock.map_seq, ih, ν'.lock.map_seq, Sub.assoc, jh, Sub.assoc]

theorem key_vertical (a : Cell μ ν) (b : Cell ν ρ) (X : Ctx.{u}) :
    (vertical a b).key X = (b.key X).thenSub (a.key X) := rfl

theorem key_horizontal (a : Cell μ μ') (b : Cell ν ν') (X : Ctx.{u}) :
    (horizontal a b).key X =
      (b.key (μ'.lock.obj X)).thenSub (ν.lock.map (a.key X)) := b.key_natural _

theorem interchange (a : Cell μ ν) (b : Cell ν ρ) (c : Cell μ' ν') (d : Cell ν' ρ')
    (X : Ctx.{u}) :
    (horizontal (vertical a b) (vertical c d)).key X =
    (vertical (horizontal a c) (horizontal b d)).key X := by
  change (ρ'.lock.map ((b.key X).thenSub (a.key X))).thenSub
    ((d.key _).thenSub (c.key _)) =
    ((ρ'.lock.map (b.key X)).thenSub (d.key _)).thenSub
      ((ν'.lock.map (a.key X)).thenSub (c.key _))
  rw [ρ'.lock.map_seq, Sub.assoc, ← Sub.assoc _ (d.key _) _, d.key_natural,
    Sub.assoc, Sub.assoc]

/-- The commuting square at a dependent type, restricted to predicates. -/
theorem key_pull (a : Cell μ ν) {X Y : Ctx.{u}} (f : Sub X Y) (P : Pred (μ.lock.obj Y)) :
    (P.pull (a.key Y)).pull (ν.lock.map f) = (P.pull (μ.lock.map f)).pull (a.key X) := by
  rw [Pred.pull_comp, Pred.pull_comp, key_natural]

end Cell
end Mode
end ModalFin
