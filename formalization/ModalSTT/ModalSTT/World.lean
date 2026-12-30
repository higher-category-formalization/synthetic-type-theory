import ModalSTT.Compose

/-! A context remembers whether the last operation was a lock. Hence
iterating a lock does not take a second quotient. A map on locked
contexts is determined uniquely by precomposition with the key. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

structure World where
  base : Double.{u}
  fixed : Bool

namespace World
open Lock Rules OpenCodes.Geometry

def live (X : Double.{u}) : World := ⟨X,false⟩
def lock (G : World.{u}) : World := ⟨G.base,true⟩

def obj (G : World.{u}) : Double.{u} := if G.fixed then Q G.base else G.base

abbrev Arr (G D : World.{u}) := Hom G.obj D.obj
abbrev Fam (G : World.{u}) := Ty G.obj
abbrev Val {G : World.{u}} (A : Fam G) := A.Value

variable {G D Z : World.{u}} {Y : Double.{u}}

def unit (G : World.{u}) : Arr G G.lock := by
  rcases G with ⟨X,b⟩
  cases b
  · exact key X
  · exact .id _

/-- The key covers each bidegree. A vertex representing the given
component can be extended by a horizontal degeneracy. -/
theorem unit_surjective (G : World.{u}) (m n : Nat) :
    Function.Surjective (G.unit.app (m := m) (n := n)) := by
  rcases G with ⟨X, b⟩
  cases b
  · intro z
    refine Quot.inductionOn z ?_
    intro x
    change X.level 0 n at x
    let r : Transfer.Arrow m 0 := ⟨fun _ => 0, fun _ => Fin.le_refl 0⟩
    refine ⟨X.pull r (.id n) x, ?_⟩
    change Lock.cls (X := X) (X.pull (.vertex 0) (.id n) (X.pull r (.id n) x)) = Lock.cls (X := X) x
    have hr : r.comp (.vertex 0) = Transfer.Arrow.id 0 :=
      Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _
    rw [X.comp, hr]
    exact congrArg (Lock.cls (X := X)) (X.id x)
  · exact fun z => ⟨z, rfl⟩

theorem cancel (G : World.{u}) {f g : Hom G.lock.obj Y}
    (h : f.comp G.unit = g.comp G.unit) : f = g := by
  apply Hom.ext
  intro m n z
  obtain ⟨x, rfl⟩ := G.unit_surjective m n z
  exact Hom.at h x

def quotient (G : World.{u}) : Hom (Q G.obj) G.lock.obj := by
  rcases G with ⟨X,b⟩
  cases b
  · exact .id _
  · exact Lock.join _

theorem quotient_key (G : World.{u}) : G.quotient.comp (key G.obj) = G.unit := by
  rcases G with ⟨X,b⟩
  cases b
  · rfl
  · exact join_key X

def expand (G : World.{u}) : Hom G.lock.obj (Q G.obj) := by
  rcases G with ⟨X,b⟩
  cases b
  · exact .id _
  · exact key _

def freeze (f : Arr G D) : Arr G.lock D.lock :=
  D.quotient.comp ((action f).comp G.expand)

theorem unit_natural (f : Arr G D) : (freeze f).comp G.unit = D.unit.comp f := by
  rw [← quotient_key D]
  have hk : (key D.obj).comp f = (action f).comp (key G.obj) := (key_natural f).symm
  rw [show (D.quotient.comp (key D.obj)).comp f = D.quotient.comp ((key D.obj).comp f) from rfl,hk]
  rcases G with ⟨X,b⟩
  cases b <;> rfl

theorem freeze_id (G : World.{u}) : freeze (Hom.id G.obj) = Hom.id G.lock.obj :=
  cancel G (unit_natural (G := G) (D := G) (.id _))

theorem freeze_comp (g : Arr D Z) (f : Arr G D) :
    freeze (g.comp f) = (freeze g).comp (freeze f) := by
  apply cancel G
  rw [unit_natural, show ((freeze g).comp (freeze f)).comp G.unit =
      (freeze g).comp ((freeze f).comp G.unit) from rfl,unit_natural]
  exact congrArg (fun k => Hom.comp k f) (unit_natural g).symm

theorem freeze_twice (f : Arr G D) : freeze (G := G.lock) (D := D.lock) (freeze f) = freeze f :=
  unit_natural (G := G.lock) (D := D.lock) (freeze f)

theorem freeze_key (G : World.{u}) : freeze (G := G) (D := G.lock) G.unit = Hom.id G.lock.obj :=
  cancel G (unit_natural (G := G) (D := G.lock) G.unit)

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
