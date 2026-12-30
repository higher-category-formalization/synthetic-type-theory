import ModalSTT.World
/-! Typed substitutions for plain and flat context extension. -/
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

namespace World
open Lock Rules OpenCodes.Geometry

variable {G D Z : World.{u}} {Y V E B : Double.{u}}

def empty : World.{u} := live unitObject

def extend (G : World.{u}) (A : Fam G) : World := live A.total
def proj (A : Fam G) : Arr (G.extend A) G := A.projection
def top (A : Fam G) : (A.pull (proj A)).Value := Sec.var _ _
def pairSub (g : Arr G D) (A : Fam D) (x : (A.pull g).Value) : Arr G (D.extend A) :=
  Sec.extend g x

def name (G : World.{u}) (f : Hom G.lock.obj B) : Hom G.obj (flat B) :=
  (flatMap f).comp G.unit

theorem constant_map {P T : Double.{u}} (f : Hom (Q P) (Q T)) : flatMap f = f := by
  apply Hom.ext; intro m n x
  let a : Transfer.Arrow m 0 := ⟨fun _ => 0,fun _ => Fin.le_refl _⟩
  have e := f.nat a (.id n) x
  change f.app (m := m) (restrict (X := P) (.id n) x) =
    restrict (X := T) (.id n) (f.app (m := 0) x) at e
  rw [restrict_id, restrict_id] at e
  exact e.symm

def back (G : World.{u}) (f : Hom G.obj (flat B)) : Hom G.lock.obj B :=
  (descend f).comp G.expand

theorem unit_expand (G : World.{u}) : G.expand.comp G.unit = key G.obj := by
  rcases G with ⟨X,b⟩
  cases b <;> rfl

theorem name_back (G : World.{u}) (f : Hom G.obj (flat B)) :
    G.name (G.back f) = f := by
  unfold name back
  have k := congrArg (flatMap (descend f)).comp (unit_expand G)
  refine Eq.trans ?_ (k.trans (Lock.eta f))
  exact congrArg (fun w => (flatMap (descend f)).comp (Hom.comp w G.unit)) (constant_map G.expand)

theorem forget_name (G : World.{u}) (f : Hom G.lock.obj B) :
    (OpenCodes.Geometry.forget B).comp (G.name f) = f.comp G.unit := by
  apply Hom.ext; intro m n x
  let a : Transfer.Arrow m 0 := ⟨fun _ => 0,fun _ => Fin.le_refl _⟩
  exact (f.nat a (.id n) (G.unit.app (m := m) x)).symm.trans
    (congrArg (f.app (m := m)) (restrict_id (G.unit.app (m := m) x)))

theorem back_name (G : World.{u}) (f : Hom G.lock.obj B) :
    G.back (G.name f) = f := by
  apply cancel G
  rw [← forget_name, name_back, forget_name]

theorem name_pull (g : Arr G D) (a : Hom D.lock.obj B) :
    G.name (a.comp (freeze g)) = (D.name a).comp g := by
  refine Eq.trans ?_ (congrArg (flatMap a).comp (unit_natural g))
  exact congrArg (fun w => (flatMap a).comp (Hom.comp w G.unit)) (constant_map (freeze g))

def scope (G : World.{u}) (A : Fam G.lock) : World :=
  live (Sec.context (flatMap A.d.p) (G.name A.name))

def pop (A : Fam G.lock) : Arr (G.scope A) G :=
  Sec.drop (flatMap A.d.p) (G.name A.name)

def bind (g : Arr G D) (A : Fam D.lock) (x : (A.pull (freeze g)).Value) :
    Arr G (D.scope A) :=
  Sec.extend g ⟨G.name x.map, by
    change G.name (A.d.p.comp x.map) = _
    exact (congrArg (G.name (B := A.d.V)) x.lies).trans (name_pull g A.name)⟩

def fresh (G : World.{u}) (A : Fam G.lock) : (A.pull (freeze (pop (G := G) A))).Value :=
  let s := Sec.var (flatMap A.d.p) (G.name A.name)
  ⟨(G.scope A).back s.map, by
    have k : A.d.p.comp ((G.scope A).back s.map) =
        (G.scope A).back ((flatMap A.d.p).comp s.map) :=
      congrArg (fun f => Hom.comp f (G.scope A).expand) (descend_post s.map A.d.p).symm
    refine k.trans ?_
    rw [s.lies]
    exact (congrArg (G.scope A).back (name_pull (pop (G := G) A) A.name).symm).trans
      (back_name _ _)⟩

theorem fresh_pair (g : Arr G D) (A : Fam D.lock) (x : (A.pull (freeze g)).Value) :
    ((fresh D A).pull (freeze (bind g A x))).map = x.map := by
  apply cancel G
  have e := unit_natural (bind g A x)
  change ((fresh D A).map.comp (freeze (bind g A x))).comp G.unit = _
  refine (congrArg (fresh D A).map.comp e).trans ?_
  have k : (fresh D A).map.comp (D.scope A).unit =
      (OpenCodes.Geometry.forget _).comp (Sec.var (flatMap A.d.p) (D.name A.name)).map := by
    rw [← forget_name]
    unfold fresh
    rw [name_back]; rfl
  exact (congrArg (fun f => Hom.comp f (bind g A x)) k).trans (forget_name G x.map)

theorem bind_fresh {A : Fam D.lock} (g : Arr G (D.scope A)) :
    bind (D := D) ((pop A).comp g) A
      ⟨((fresh D A).pull (freeze g)).map, by
        rw [freeze_comp]; exact (fresh D A).lies |> congrArg (fun f => Hom.comp f (freeze g))⟩ = g := by
  apply Hom.ext; intro m n x
  apply Subtype.ext; refine Prod.ext rfl ?_
  have k : (D.scope A).name (fresh D A).map = (Sec.var (flatMap A.d.p) (D.name A.name)).map :=
    name_back _ _
  exact Hom.at ((name_pull g (fresh D A).map).trans (congrArg (fun f => Hom.comp f g) k)) x

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
