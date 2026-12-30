import Weighted.Tests
import Foundation.RSTT.Ordinary.Derived.Extension.ProductFaces

/-!
# Interpreting the shape inclusion of 5.20

A presentation identifies a simplicial set with a Foundation shape,
and a subobject with a smaller shape. Products of presentations give
the comparison for the pushout product. In particular the comparisons
for boundaries and horns give the generating maps of A.23(2).
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Ordinary Interpretation Double
universe u v w

variable {I J : Cube sig} {φ ψ : Shape I} {χ ζ : Shape J} {k l : Nat}
  {A : Space.{u}} {B : Space.{v}} {P : Part A} {Q : Part B}

def pushIncl (i : Shape.Inclusion theory φ ψ) (j : Shape.Inclusion theory χ ζ) :
    Shape.Inclusion theory (pushoutProduct φ ψ χ ζ) (ψ.product ζ) :=
  .fromUnion (i.product (.refl ζ)) ((Shape.Inclusion.refl ψ).product j)

def source (i : Shape.Inclusion theory φ ψ) (z : (shape φ).level k) :
    (shape ψ).level k := (inclusion i).app z

/-- The inverse to a levelwise bijective natural map is natural. -/
def invert (f : Map A B) (g : ∀ {k}, B.level k → A.level k)
    (left : ∀ {k} (x : A.level k), g (f.app x) = x)
    (right : ∀ {k} (y : B.level k), f.app (g y) = y) : Iso A B where
  toMap := f
  inv := {
    app := g
    nat := by
      intro l k a y
      rw [← left (A.pull a (g y)), f.nat, right] }
  left := left
  right := right

theorem split_val {z : Value k} (h : (chain k).Sorted (.prod I J) z) :
    Val.pair z.fst z.snd = z := by cases h; rfl

theorem split_test {z : Value k} (h : (chain k).Contains (ψ.product ζ) z) :
    (chain k).Contains ψ z.fst ∧ (chain k).Contains ζ z.snd :=
  contains_product.mp (by rw [split_val h.1]; exact h)

def pairMap (e : Iso A (shape ψ)) (f : Iso B (shape ζ)) :
    Map (times A B) (shape (ψ.product ζ)) where
  app x := ⟨.pair (e.toMap.app x.1).val (f.toMap.app x.2).val,
    contains_product.mpr ⟨(e.toMap.app x.1).property,(f.toMap.app x.2).property⟩⟩
  nat a x := by
    have h := congr (congrArg Val.pair (congrArg Subtype.val (e.toMap.nat a x.1)))
      (congrArg Subtype.val (f.toMap.nat a x.2))
    exact Subtype.ext h

def pairIso (e : Iso A (shape ψ)) (f : Iso B (shape ζ)) :
    Iso (times A B) (shape (ψ.product ζ)) :=
  invert (pairMap e f)
    (fun z => (e.inv.app ⟨z.val.fst,(split_test z.property).1⟩,
      f.inv.app ⟨z.val.snd,(split_test z.property).2⟩))
    (fun x => Prod.ext (e.left x.1) (f.left x.2)) (by
      intro k z
      have a := congrArg Subtype.val (e.right (n := k) ⟨z.val.fst,(split_test z.property).1⟩)
      have b := congrArg Subtype.val (f.right (n := k) ⟨z.val.snd,(split_test z.property).2⟩)
      exact Subtype.ext ((congr (congrArg Val.pair a) b).trans (split_val z.property.1)))

structure Presentation (P : Part A) (i : Shape.Inclusion theory φ ψ) where
  iso : Iso A (shape ψ)
  test : ∀ {k} (a : A.level k), P.test a ↔ (chain k).Contains φ (iso.toMap.app a).val

namespace Presentation
variable {i : Shape.Inclusion theory φ ψ} {j : Shape.Inclusion theory χ ζ}
  (e : Presentation P i)

def sub : Map P.obj (shape φ) where
  app a := ⟨(e.iso.toMap.app a.val).val,(e.test a.val).mp a.property⟩
  nat f a := by
    have h := congrArg Subtype.val (e.iso.toMap.nat f a.val)
    exact Subtype.ext h

def read (z : (shape φ).level k) : P.obj.level k :=
  ⟨e.iso.inv.app (source i z), (e.test _).mpr (by rw [e.iso.right]; exact z.property)⟩

def square : Square P.into (inclusion i) where
  target := e.iso
  source := invert e.sub e.read (fun x => Subtype.ext (e.iso.left x.val))
    (fun z => by
      have h := congrArg Subtype.val (e.iso.right (source i z))
      exact Subtype.ext h)
  comm _ := rfl

def cross (f : Presentation Q j) : Presentation (P.cross Q) (pushIncl i j) where
  iso := pairIso e.iso f.iso
  test z := by
    change (P.test z.1 ∨ Q.test z.2) ↔ (chain _).Contains (pushoutProduct φ ψ χ ζ)
      (.pair (e.iso.toMap.app z.1).val (f.iso.toMap.app z.2).val)
    rw [pushoutProduct, contains_union, contains_product, contains_product,
      e.test, f.test]
    simp only [(e.iso.toMap.app z.1).property, (f.iso.toMap.app z.2).property,
      and_true, true_and]

def boundary (d : Nat) : Presentation (rim d) (boundaryInSimplex d) :=
  ⟨Simplex.iso d,fun a => (rim_iff a).trans ((Faces.all d).test a).symm⟩

def horn : Presentation inner horn₂₁InSimplex :=
  ⟨Simplex.iso 2,fun a => (Faces.inner.test a).symm⟩

end Presentation

def rs520 (m : Nat) := inclusion (pushIncl (boundaryInSimplex m) horn₂₁InSimplex)

/-- Compare the actual syntactic map, including the order of the factors. -/
def compare520 (m : Nat) : Square (generator m) (rs520 m) :=
  ((Presentation.boundary m).cross Presentation.horn).square

/-- Any derivation of the inclusion, in particular the inclusion field
of a 5.20 witness, gives the same comparison. Only the membership
proof inside the target subtype can depend on the derivation. -/
def compare520At (m : Nat) (i : Shape.Inclusion theory
    (pushoutProduct (boundary m) (simplex m) horn₂₁ (simplex 2))
    ((simplex m).product (simplex 2))) : Square (generator m) (inclusion i) :=
  compare520 m

theorem rs55_rs520 (X : Double.{w}) :
    RectangleTest (Double.rs55 X) ↔ ∀ m, BoundaryTest (restriction (rs520 m) X) :=
  (rs55 X).trans (forall_congr' fun m => (invariant (restrictSquare (compare520 m) X)).symm)

end RSTT.Simplicial.Transfer.Weighted
