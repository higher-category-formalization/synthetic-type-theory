import FamilyTransfer.Lifts.Classify

/-!
# Relative lifting and strict unique lifting

One test is posed relative to all rectangle boundaries. A second test
chooses unique lifts already over arbitrary generalized elements.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

open Start

/-- Give an arrow, an initial value, and a partial lift over the parameter j. -/
def ExtendAlong (j : Hom V W) (p : Hom E A) : Prop :=
  ∀ {x y : Hom W A} (f : Directed x y) (u : Sec p x) (a : Lift (f.pre j) (u.pull j)),
    ∃ b : Lift f u, b.pull j = a

theorem lifting (j : Hom V W) (p : Hom E A) :
    Lifts j (a29 p) ↔ ExtendAlong j p := by
  constructor
  · intro h x y f u a
    obtain ⟨l,hj,hk⟩ := h a.sectionOf.map (input f u)
      (a.sectionOf.lies.trans (input_pull f u j))
    refine ⟨Lift.ofSection ⟨l,hk⟩, Lift.ext ?_⟩
    exact (congrArg uncurry hj).trans (uncurry_curry _)
  · intro h l k m
    have e := (classify _ _).mp m
    let a : Lift ((arrow k).pre j) ((origin k).pull j) := ⟨uncurry l, e.1, e.2⟩
    obtain ⟨b,hb⟩ := h (arrow k) (origin k) a
    refine ⟨curry b.run, ?_, b.sectionOf.lies.trans (reconstruct k)⟩
    exact (curry_pre j b.run).symm.trans
      ((congrArg curry (congrArg Lift.run hb)).trans (curry_uncurry _))

/-- The extension test for a left fibration, in the presheaf language. -/
def Wall (p : Hom E A) : Prop := ∀ m n, ExtendAlong (boundaryMap m n) p

theorem wall_a29 (p : Hom E A) : Wall p ↔ RectangleTest (a29 p) :=
  ⟨fun h i j => (lifting _ _).mpr (h i j), fun h i j => (lifting _ _).mp (h i j)⟩

theorem wall_display (p : Hom E A) :
    Wall p ↔ RectangleTest (Extension.display initialFace p) :=
  (wall_a29 p).trans (Start.test p).symm

/-- The strict condition is data, so transport needs no choice principle. -/
abbrev Strict (p : Hom E A) := Inverse (a29 p)

namespace Strict

def lift (s : Strict p) (f : Directed x y) (u : Sec p x) : Lift f u :=
  Lift.ofSection ⟨s.inv.comp (input f u), Hom.ext fun z => Hom.at s.right ((input f u).app z)⟩

theorem unique (s : Strict p) (l : Lift f u) : s.lift f u = l := by
  have e : s.inv.comp (input f u) = l.sectionOf.map :=
    Hom.ext fun z => (congrArg s.inv.app (Hom.at l.sectionOf.lies z).symm).trans (Hom.at s.left _)
  exact Lift.ext ((congrArg uncurry e).trans (uncurry_curry _))

theorem natural (s : Strict p) (f : Directed x y) (u : Sec p x) (j : Hom V W) :
    s.lift (f.pre j) (u.pull j) = (s.lift f u).pull j := s.unique _

theorem outgoing (s : Strict p) (a : Outgoing f u) : (s.lift f u).pack = a :=
  (congrArg Lift.pack (s.unique (Lift.forget a))).trans (Lift.pack_forget a)

theorem wall (s : Strict p) : Wall p := (wall_a29 _).mpr s.test

def display (s : Strict p) : Inverse (Extension.display initialFace p) :=
  (Start.compare p).symm.transfer s

/-- A choice for the universal input, plus uniqueness at the universal
arrow, supplies both sides of the inverse. These two parameter objects
may live in different Lean universes. -/
def ofUniversal (l : Lift (arrow (Hom.id (Inputs p))) (origin (Hom.id (Inputs p))))
    (h : ∀ a b : Lift (arrow (a29 p)) (origin (a29 p)), a = b) : Strict p where
  inv := curry l.run
  left := by
    let a : Lift (arrow (a29 p)) (origin (a29 p)) :=
      ⟨uncurry (Hom.id _), rfl, rfl⟩
    have e := h (l.pull (a29 p)) a
    exact uncurry_inj ((uncurry_pre _ _).trans
      ((congrArg (fun k => Hom.comp k (over (a29 p) _)) (uncurry_curry l.run)).trans
        (congrArg Lift.run e)))
  right := l.sectionOf.lies.trans (reconstruct _)

end Strict
end RSTT.Simplicial.Families.Covariant
