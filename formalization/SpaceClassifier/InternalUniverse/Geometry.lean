import InternalUniverse.Local
import Weighted.Subsets

/-!
# Two concrete classifiers for lifting conditions

The wall and horn tests have the same representable targets but classify
different displays. Their relationship to a chosen model structure is a
separate comparison.
-/

namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double
universe u v w
variable {E : Double.{v}} {P : Double.{w}}

def walls : Tests where
  Index := Nat × Nat
  m j := j.1
  n j := j.2
  domain j := wall j.1 j.2
  inc j := boundaryMap j.1 j.2

theorem walls_iff (p : Hom E P) : walls.Pass p ↔ RectangleTest p :=
  ⟨fun h m n => h (m,n),fun h j => h j.1 j.2⟩

theorem wall_generic : RectangleTest (Tests.family.{u} walls) :=
  (walls_iff _).mp walls.generic_pass

theorem wall_classifier (p : Hom E P) :
    Nonempty (Classification p (Tests.family.{u} walls)) ↔
      Nonempty (Presentation.{u} p) ∧ RectangleTest p :=
  (walls.classified p).trans (and_congr_right fun _ => walls_iff p)

/-- A boundary in the horizontal direction together with a horn in the
vertical one. Positive vertical dimension is built into the index. -/
def hornWall (m n : Nat) (j : Fin (n+2)) : Double where
  level k l := {z : Arrow k m × Arrow l (n+1) //
    misses z.1 ∨ (Weighted.hornPart j).test z.2}
  pull a b z := ⟨(z.val.1.comp a,z.val.2.comp b), Or.imp
    (fun h => misses_comp h a) ((Weighted.hornPart j).stable b) z.property⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

def hornMap (m n : Nat) (j : Fin (n+2)) : Hom (hornWall m n j) (rectangle m (n+1)) :=
  ⟨fun z => z.val,fun _ _ _ => rfl⟩

def horns : Tests where
  Index := Nat × (Σ n : Nat, Fin (n+2))
  m j := j.1
  n j := j.2.1 + 1
  domain j := hornWall j.1 j.2.1 j.2.2
  inc j := hornMap j.1 j.2.1 j.2.2

def HornTest (p : Hom E P) : Prop := ∀ m n j, Lifts (hornMap m n j) p

theorem horns_iff (p : Hom E P) : horns.Pass p ↔ HornTest p :=
  ⟨fun h m n j => h (m,⟨n,j⟩),fun h j => h j.1 j.2.1 j.2.2⟩

theorem horn_generic : HornTest (Tests.family.{u} horns) :=
  (horns_iff _).mp horns.generic_pass

theorem horn_classifier (p : Hom E P) :
    Nonempty (Classification p (Tests.family.{u} horns)) ↔
      Nonempty (Presentation.{u} p) ∧ HornTest p :=
  (horns.classified p).trans (and_congr_right fun _ => horns_iff p)

/-- The desired input from geometry only concerns an external lifting
property of one display, independently of the context and boundary data. -/
def horn_closed {K L : Double.{0}} (i : Hom K L)
    (preserves : ∀ {A B : Double.{u+1}} (p : Hom A B),
      HornTest p → HornTest (Extension.display i p)) :
    Closure i (Tests.family.{u} horns) (Tests.family.{u} horns) :=
  horns.close i ((horns_iff _).mpr (preserves _ horn_generic))

end RSTT.Simplicial.Families.Universe
