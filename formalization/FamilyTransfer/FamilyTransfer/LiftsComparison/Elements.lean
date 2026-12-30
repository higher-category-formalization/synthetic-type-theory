import FamilyTransfer.LiftsComparison.Nerves
import FamilyTransfer.Lifts.Total
import FamilyTransfer.NerveYoneda.Naturality

/-!
# Transport through the display of elements

The general endpoint construction computes the ordinary action at the
first vertex of every parameter simplex. A fiberwise map automatically
preserves these actions.
-/
namespace RSTT.Simplicial.Families.LiftComparison
open Transfer Transfer.Double Transfer.Geometric Geometric.Nerves Transfer.NerveYoneda Covariant
universe a e w u v r s

variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x}

universe t
namespace Elements
variable {C : Cat.{u,v}} {F : Family.{u,v,r} C} {G : Family.{u,v,t} C}
  {a b : Hom W C.object} {m n : Nat}

/-- A strict witness at all parameter universes, obtained using two universal lifts. -/
def witness (F : Family C) : Strict F.π := strict F.starts F.starts

def segal (F : Family C) : Inverse (rs55 F.total) := (witness F).segal C.rs55Inverse

def path (g : Hom (prod W intervalObject) C.object) :
    Directed (g.comp (pinAt W 0)) (g.comp (pinAt W 1)) := ⟨g,rfl,rfl⟩

variable (g : Hom (prod W intervalObject) C.object) (l : Sec F.π (g.comp (pinAt W 0)))

theorem lift_map : ((witness F).lift (path g) l).run = (Family.lift g l).map :=
  congrArg Lift.run (agree (witness F) F.starts (path g) l)

theorem transport : (witness F).transport (path g) l = Family.transport g l :=
  Sec.ext (congrArg (fun h => Hom.comp h (pinAt W 1)) (lift_map g l))

theorem value (z : W.level m n) :
    Family.value ((witness F).transport (path g) l) z =
      F.map (Cylinder.vertical g z (constAt 1) 0) (Family.value l z) := by
  rw [transport]
  exact Family.transport_value g l z

/-- Fiberwise naturality at arbitrary directed arrows and parameters. -/
theorem natural (h : Sec G.π F.π) (f : Directed a b) (u : Sec F.π a) :
    (witness G).transport f (Family.act h u) = Family.act h ((witness F).transport f u) :=
  DisplayMap.fiberwise h (witness F) (witness G) f u

theorem action (h : Sec G.π F.π) (u : Sec F.π a) (z : W.level m n) :
    Family.value (Family.act h u) z = (Family.read h).app _ (Family.value u z) := by
  apply Family.unpack_value
  change h.map.app (u.map.app z) = _
  rw [Family.unpack u]
  exact Family.onFiber_all h _

theorem commute (h : Sec G.π F.π) (z : W.level m n) :
    G.map (Cylinder.vertical g z (constAt 1) 0) ((Family.read h).app _ (Family.value l z)) =
      (Family.read h).app _ (F.map (Cylinder.vertical g z (constAt 1) 0) (Family.value l z)) := by
  erw [← action h l z, ← value g (Family.act h l) z, natural, action, value]
  rfl

end Elements
end RSTT.Simplicial.Families.LiftComparison
