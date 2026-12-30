import Weighted.Tests

/-!
# Relative matching maps

In horizontal degree m the weighted limit {Δ[m],X} is naturally the
vertical simplicial set of m-simplices. We use {∂Δ[m],X} as the matching
object. Boundary lifting for the relative matching map agrees with the
bisimplicial rectangle lifting test, for arbitrary maps X → Y.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v w t s

variable {A : Space.{u}} {B : Space.{v}} {C : Space.{w}} {X : Double.{t}} {Y : Double.{s}}

def column (X : Double.{t}) (m : Nat) : Space where
  level n := X.level m n
  pull a z := X.pull (.id m) a z
  id z := X.id z
  comp a b z := X.comp (.id m) a (.id m) b z

def yoneda (X : Double.{t}) (m : Nat) : Iso (limit (standard m) X) (column X m) where
  toMap := {
    app := fun {n} z => z.app (top m n)
    nat := fun {k n} f z => z.nat (.id m) f (top m n) }
  inv := {
    app := fun z => {
      app := fun a => X.pull a.1 a.2 z
      nat := fun a b w => (X.comp w.1 w.2 a b z).symm }
    nat := by
      intro k n a z
      exact Hom.ext fun w => X.comp (.id m) a w.1 w.2 z }
  left z := Hom.ext fun w => (z.nat w.1 w.2 (top m _)).symm
  right z := X.id z

namespace Matching

variable (i : Map A B) (p : Hom X Y)

/-- The pullback {A,X} ×_{ {A,Y} } {B,Y}. -/
def target : Space where
  level n := {z : (limit A X).level n × (limit B Y).level n //
    (image A p).app z.1 = (restriction i Y).app z.2}
  pull a z := ⟨((limit A X).pull a z.val.1,(limit B Y).pull a z.val.2),
    congrArg ((limit A Y).pull a) z.property⟩
  id _ := rfl
  comp _ _ _ := rfl

def fst : Map (target i p) (limit A X) := ⟨fun z => z.val.1,fun _ _ => rfl⟩
def snd : Map (target i p) (limit B Y) := ⟨fun z => z.val.2,fun _ _ => rfl⟩

def pair (f : Map C (limit A X)) (g : Map C (limit B Y))
    (e : (image A p).comp f = (restriction i Y).comp g) : Map C (target i p) :=
  ⟨fun z => ⟨(f.app z,g.app z),atLevel e z⟩,
   fun a z => Subtype.ext (Prod.ext (f.nat a z) (g.nat a z))⟩

theorem equal {f g : Map C (target i p)}
    (a : (fst i p).comp f = (fst i p).comp g)
    (b : (snd i p).comp f = (snd i p).comp g) : f = g :=
  Map.ext fun z => Subtype.ext (Prod.ext (atLevel a z) (atLevel b z))

def relative : Map (limit B X) (target i p) :=
  pair i p (restriction i X) (image B p) rfl

end Matching

namespace Side
open Matching

variable (P : Part A) (p : Hom X Y) (n : Nat)

/-- A lift through the comparison to the pullback amounts to
a compatible extension into X over a specified map to Y. -/
theorem relative_test :
    HasLift (rim n).into (relative P.into p) ↔ Lifts (into P n) p := by
  let i := P.into
  let j := (rim n).into
  let a := left P n
  let b := right P n
  let c := cover P n
  constructor
  · intro h f g e
    have l : transpose (p.comp (f.comp b)) = transpose (g.comp (external i (idMap (standard n)))) :=
      congrArg transpose (congrArg (fun z => Hom.comp z b) e)
    let t := pair i p (transpose (f.comp b)) (transpose g) l
    have k : (relative i p).comp (transpose (f.comp a)) = t.comp j := by
      apply equal
      · exact natural_parameter j (f.comp b)
      · exact (congrArg transpose (congrArg (fun z => Hom.comp z a) e)).trans
          (natural_parameter j g)
    obtain ⟨w,u,v⟩ := h (transpose (f.comp a)) t k
    refine ⟨untranspose w,c.unique ?_ ?_,?_⟩
    · exact (congrArg untranspose u).trans (untranspose_transpose (f.comp a))
    · have r := congrArg (fst i p).comp v
      exact (congrArg untranspose r).trans (untranspose_transpose (f.comp b))
    · have r := congrArg (snd i p).comp v
      exact (congrArg untranspose r).trans (untranspose_transpose g)
  · intro h f g e
    let t := (fst i p).comp g
    let u := (snd i p).comp g
    have x : (restriction i X).comp f = t.comp j := congrArg (fst i p).comp e
    have y : (image P.obj p).comp t = (restriction i Y).comp u := Map.ext fun z => (g.app z).property
    have z : (image A p).comp f = u.comp j := congrArg (snd i p).comp e
    obtain ⟨w, l, r, _⟩ := c.universal (f := untranspose f) (g := untranspose t)
      (congrArg untranspose x)
    have k : p.comp w = (untranspose u).comp (into P n) :=
      c.unique ((congrArg p.comp l).trans (congrArg untranspose z))
        ((congrArg p.comp r).trans (congrArg untranspose y))
    obtain ⟨d,s,q⟩ := h w (untranspose u) k
    refine ⟨transpose d,?_,equal i p ?_ ?_⟩
    · have m := (congrArg (fun z => Hom.comp z a) s).trans l
      exact (natural_parameter j d).symm.trans
        ((congrArg transpose m).trans (transpose_untranspose f))
    · have m := (congrArg (fun z => Hom.comp z b) s).trans r
      exact (congrArg transpose m).trans (transpose_untranspose t)
    · exact (congrArg transpose q).trans (transpose_untranspose u)

end Side

def MatchingTest (p : Hom X Y) :=
  ∀ m, BoundaryTest (Matching.relative (rim m).into p)

theorem matching_test (p : Hom X Y) : MatchingTest p ↔ RectangleTest p :=
  ⟨fun h m n => (Side.relative_test (rim m) p n).mp (h m n),
   fun h m n => (Side.relative_test (rim m) p n).mpr (h m n)⟩

end RSTT.Simplicial.Transfer.Weighted
