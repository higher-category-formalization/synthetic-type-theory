import Diagrams.Geometry.Ground

/-! Figure 3. Pull the two guards back to the entire ordinary context.
Agreement on the intersection, including all restrictions of a cell,
makes the amalgamation natural even if the selected branch changes. -/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Transfer Transfer.Double Families
universe u

variable {X E V W : Double.{u}} {n : Nat} {B : Base theory.bare n}

abbrev HoldsAt (r : Hom X (base B)) (p : Tope sig n) {m k} (z : X.level m k) :=
  (chain m).test (r.app z).2.val p

theorem along (r : Hom X (base B)) (p : Tope sig n) {m k i j}
    (s : Transfer.Arrow i m) (t : Transfer.Arrow j k) (z : X.level m k)
    (h : HoldsAt r p z) : HoldsAt r p (X.pull s t z) := by
  unfold HoldsAt
  rw [r.nat]
  exact shift_test s _ p h

def face (r : Hom X (base B)) (p : Tope sig n) : Double.{u} where
  level m k := {z : X.level m k // HoldsAt r p z}
  pull i j z := ⟨X.pull i j z.val,along r p i j z.val z.property⟩
  id z := Subtype.ext (X.id z.val)
  comp a b c d z := Subtype.ext (X.comp a b c d z.val)

def inc (r : Hom X (base B)) (p : Tope sig n) : Hom (face r p) X :=
  ⟨fun z => z.val, fun _ _ _ => rfl⟩

variable {p q : Tope sig n} {r : Hom X (base B)} {d : Hom E V} {a : Hom X V}

def abort (h : Holds B .bot) (r : Hom X (base B)) (a : Hom X V) : Sec d a :=
  ⟨⟨fun z => False.elim (trueAt (r.app z).2 h),
    fun _ _ z => False.elim (trueAt (r.app z).2 h)⟩,
    Hom.ext fun z => False.elim (trueAt (r.app z).2 h)⟩

theorem empty (h : Holds B .bot) (r : Hom X (base B)) (s t : Sec d a) : s = t :=
  Sec.ext (Hom.ext fun z => False.elim (trueAt (r.app z).2 h))

theorem separated (h : Holds B (.disj p q)) (r : Hom X (base B)) (s t : Hom X E)
    (l : s.comp (inc r p) = t.comp (inc r p))
    (k : s.comp (inc r q) = t.comp (inc r q)) : s = t := by
  apply Hom.ext; intro m i z
  rcases trueAt (r.app z).2 h with u|v
  · exact Hom.at l ⟨z,u⟩
  · exact Hom.at k ⟨z,v⟩

structure Branches (r : Hom X (base B)) (p q : Tope sig n) (d : Hom E V) (a : Hom X V) where
  cover : Holds B (.disj p q)
  left : Sec d (a.comp (inc r p))
  right : Sec d (a.comp (inc r q))
  agree : ∀ {m k} (z : X.level m k) (l : HoldsAt r p z) (u : HoldsAt r q z),
    left.map.app ⟨z,l⟩ = right.map.app ⟨z,u⟩

namespace Branches
variable (b : Branches r p q d a)
noncomputable section
open Classical

def select {m k} (z : X.level m k) : E.level m k :=
  if l : HoldsAt r p z then b.left.map.app ⟨z,l⟩
  else b.right.map.app ⟨z,Or.resolve_left (trueAt (r.app z).2 b.cover) l⟩

theorem onLeft {m k} (z : X.level m k) (l : HoldsAt r p z) :
    b.select z = b.left.map.app ⟨z,l⟩ := dite_eq_left l

theorem onRight {m k} (z : X.level m k) (u : HoldsAt r q z) :
    b.select z = b.right.map.app ⟨z,u⟩ := by
  by_cases l : HoldsAt r p z
  · exact (b.onLeft z l).trans (b.agree z l u)
  · exact dite_eq_right l

def glue : Sec d a where
  map := ⟨b.select,by
    intro k l m n i j z
    rcases trueAt (r.app z).2 b.cover with h|h
    · rw [b.onLeft _ (along r p i j z h),b.onLeft z h]
      exact b.left.map.nat i j ⟨z,h⟩
    · rw [b.onRight _ (along r q i j z h),b.onRight z h]
      exact b.right.map.nat i j ⟨z,h⟩⟩
  lies := by
    apply Hom.ext; intro m k z
    change d.app (b.select z) = _
    rcases trueAt (r.app z).2 b.cover with h|h
    · rw [b.onLeft z h]; exact Hom.at b.left.lies ⟨z,h⟩
    · rw [b.onRight z h]; exact Hom.at b.right.lies ⟨z,h⟩

theorem betaL : b.glue.pull (inc r p) = b.left :=
  Sec.ext (Hom.ext fun z => b.onLeft z.val z.property)

theorem betaR : b.glue.pull (inc r q) = b.right :=
  Sec.ext (Hom.ext fun z => b.onRight z.val z.property)

theorem unique (s : Sec d a) (l : s.pull (inc r p) = b.left)
    (k : s.pull (inc r q) = b.right) : s = b.glue :=
  Sec.ext (separated b.cover r _ _ (congrArg Sec.map (l.trans b.betaL.symm))
    (congrArg Sec.map (k.trans b.betaR.symm)))

def onFace (g : Hom W X) (r : Hom X (base B)) (p : Tope sig n) :
    Hom (face (r.comp g) p) (face r p) :=
  ⟨fun z => ⟨g.app z.val,z.property⟩,fun i j z => Subtype.ext (g.nat i j z.val)⟩

def pull (g : Hom W X) : Branches (r.comp g) p q d (a.comp g) :=
  ⟨b.cover, b.left.pull (onFace g r p), b.right.pull (onFace g r q),
    fun z l u => b.agree (g.app z) l u⟩

theorem natural (g : Hom W X) : b.glue.pull g = (b.pull g).glue :=
  (b.pull g).unique _ (congrArg (fun t => Sec.pull t (onFace g r p)) b.betaL)
    (congrArg (fun t => Sec.pull t (onFace g r q)) b.betaR)

end
end Branches
end RSTT.Simplicial.Split.Geometry
