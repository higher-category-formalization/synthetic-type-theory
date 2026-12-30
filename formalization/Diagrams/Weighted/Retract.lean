import Weighted.Coface
import Weighted.Tests

/-!
# Every inner horn from the single two-dimensional horn

For an inner vertex j collapse [m] onto [2] by classifying positions
before, at and after j. On [m] × [2] keep the first coordinate whenever
the second is its class, and return j otherwise. This is monotone and
sends either horn into the horizontal horn. The resulting retraction
is natural also in the vertical simplex.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u

namespace Clamp

variable {k m : Nat} (j : Fin (m+1)) (n : Nat)

def classify : Arrow m 2 where
  fn a := if a < j then 0 else if j < a then 2 else 1
  mono := by
    intro a b h
    split <;> split <;> try split <;> try split
    all_goals first | decide | omega

def clip (a : Fin (m+1)) (b : Fin 3) : Fin (m+1) :=
  if b = 0 then (if a < j then a else j)
  else if b = 2 then (if j < a then a else j) else j

theorem clip_mono {a a' : Fin (m+1)} {b b' : Fin 3} (h : a ≤ a') (p : b ≤ b') :
    clip j a b ≤ clip j a' b' := by
  unfold clip
  have t : (2 : Fin 3).val = 2 := rfl
  have z : (0 : Fin 3).val = 0 := rfl
  repeat' first | split
  all_goals omega

def cut (a : Arrow k m) (b : Arrow k 2) : Arrow k m where
  fn i := clip j (a i) (b i)
  mono h := clip_mono j (a.mono h) (b.mono h)

theorem section_law (a : Arrow k m) : cut j a ((classify j).comp a) = a := by
  apply Arrow.ext
  intro i
  change clip j (a i) (if a i < j then 0 else if j < a i then 2 else 1) = a i
  split
  · next h => simp [clip,h]
  · split
    · next h => simp [clip,h]
    · simp [clip]; omega

theorem left_horn {a : Arrow k m} (h : (hornPart j).test a) (b : Arrow k 2) :
    (hornPart j).test (cut j a b) := by
  obtain ⟨v,l,r⟩ := h
  refine ⟨v,l,fun i => ?_⟩
  change clip j (a i) (b i) ≠ v
  unfold clip
  repeat' first | split
  all_goals first | exact r i | exact Ne.symm l

variable (lo : 0 < j.val) (hi : j.val < m)

include lo hi in
theorem right_horn (a : Arrow k m) {b : Arrow k 2} (h : inner.test b) :
    (hornPart j).test (cut j a b) := by
  obtain ⟨v,d,r⟩ := h
  have e : v = 0 ∨ v = 2 :=
    (show ∀ x : Fin 3, x ≠ 1 → x = 0 ∨ x = 2 by decide) v d
  have i0 : (0 : Fin (m+1)).val = 0 := rfl
  have i2 : (Fin.last m).val = m := rfl
  have b0 : (0 : Fin 3).val = 0 := rfl
  have b2 : (2 : Fin 3).val = 2 := rfl
  rcases e with rfl|rfl
  · refine ⟨0,by omega,fun i => ?_⟩
    have p := r i
    change clip j (a i) (b i) ≠ 0
    unfold clip
    repeat' first | split
    all_goals first | contradiction | omega
  · refine ⟨Fin.last m,by omega,fun i => ?_⟩
    have p := r i
    change clip j (a i) (b i) ≠ Fin.last m
    unfold clip
    repeat' first | split
    all_goals first | contradiction | omega

def first : Hom (prod (Side.obj (hornPart j) n) (horiz (standard 2)))
    (Side.obj (hornPart j) n) where
  app z := ⟨(cut j z.1.val.1 z.2,z.1.val.2),
    Or.imp (fun h => left_horn j h z.2) id z.1.property⟩
  nat _ _ _ := rfl

def second (lo : 0 < j.val) (hi : j.val < m) :
    Hom (prod (rectangle m n) (horiz inner.obj)) (Side.obj (hornPart j) n) where
  app z := ⟨(cut j z.1.1 z.2.val,z.1.2),.inl (right_horn j lo hi z.1.1 z.2.property)⟩
  nat _ _ _ := rfl

def diagonal : Hom (rectangle m n) (prod (rectangle m n) (horiz (standard 2))) :=
  ⟨fun z => (z,(classify j).comp z.1),fun _ _ _ => rfl⟩

include lo hi in
theorem fills {X : Double.{u}}
    (h : Extends (Side.into (hornPart j) n) (horizontal inner.into) X) :
    Fills (Side.into (hornPart j) n) X := by
  intro f
  obtain ⟨d,l,_⟩ := h (f.comp (first j n)) (f.comp (second j n lo hi)) rfl
  refine ⟨d.comp (diagonal j n),Hom.ext ?_⟩
  intro k t z
  have e := Hom.at l (m := k) (n := t) (z,(classify j).comp z.val.1)
  exact e.trans (congrArg f.app (Subtype.ext (Prod.ext (section_law j z.val.1) rfl)))

end Clamp

/-- Definition A.20 expressed by boundary lifting, prior to the
separate Reedy fibrancy condition on X. -/
def HornTest (X : Double.{u}) : Prop :=
  ∀ m (j : Fin (m+1)), 0 < j.val → j.val < m →
    BoundaryTest (restriction (hornPart j).into X)

theorem to_horns {X : Double.{u}} (h : RectangleTest (Double.a22 X)) :
    HornTest X := by
  intro m j lo hi n
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ m =>
    have e : RectangleTest (restrict (horizontal inner.into) X) :=
      ((restrictionSquare (compareBox inner.into) X).test).mpr h
    apply (Side.test _ _ _).mpr
    exact Clamp.fills j n lo hi ((Double.transpose _ _ X).mp (Coface.lift j n e))

/-- One direction of A.23 for these weighted lifting tests, proved
by the missing-face attachment and the explicit ordinal retraction. -/
theorem generators_to_horns {X : Double.{u}}
    (h : ∀ m, BoundaryTest (restriction (generator m) X)) :
    HornTest X := to_horns ((a22 X).mpr h)

theorem rs55_to_horns {X : Double.{u}} (h : RectangleTest (Double.rs55 X)) :
    HornTest X := to_horns ((restriction_test X).mp h)

end RSTT.Simplicial.Transfer.Weighted
