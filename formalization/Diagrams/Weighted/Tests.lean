import Weighted.Interchange

/-!
# The second transposition in the proof of RS A.21

The statement is about explicit lifting properties. Neither Reedy
fibrancy nor a model structure is needed to perform these steps.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v w x t

variable {A : Space.{u}} {B : Space.{v}} {C : Space.{w}} {D : Space.{x}}

/-- Move a square of weights through the contravariant weighted limit. -/
def induced (e : Iso A B) (X : Double.{t}) : Iso (limit B X) (limit A X) where
  toMap := restriction e.toMap X
  inv := restriction e.inv X
  left f := Hom.ext fun z => congrArg f.app (Prod.ext (e.right z.1) rfl)
  right f := Hom.ext fun z => congrArg f.app (Prod.ext (e.left z.1) rfl)

def restrictSquare {i : Map A B} {j : Map C D} (e : Square i j) (X : Double.{t}) :
    Square (restriction j X) (restriction i X) where
  source := induced e.target X
  target := induced e.source X
  comm f := Hom.ext fun z => congrArg f.app (Prod.ext (e.comm z.1).symm rfl)

def swap {i : Map A B} {j : Map C D} (e : Square i j) : Square j i where
  source := ⟨e.source.inv,e.source.toMap,e.source.right,e.source.left⟩
  target := ⟨e.target.inv,e.target.toMap,e.target.right,e.target.left⟩
  comm z := by
    change e.target.inv.app (j.app z) = i.app (e.source.inv.app z)
    have h := congrArg e.target.inv.app (e.comm (e.source.inv.app z))
    rw [e.target.left, e.source.right] at h
    exact h.symm

theorem transport {i : Map A B} {j : Map C D} (e : Square i j)
    {U V : Space} {b : Map U V} (h : HasLift b i) : HasLift b j := by
  intro f g v
  have q : i.comp (e.source.inv.comp f) = (e.target.inv.comp g).comp b :=
    Map.ext fun z => ((swap e).comm (f.app z)).symm.trans
      (congrArg e.target.inv.app (atLevel v z))
  obtain ⟨a, l, r⟩ := h _ _ q
  exact ⟨e.source.toMap.comp a,
    Map.ext fun z => (congrArg e.source.toMap.app (atLevel l z)).trans (e.source.right _),
    Map.ext fun z => (e.comm (a.app z)).symm.trans
      ((congrArg e.target.toMap.app (atLevel r z)).trans (e.target.right _))⟩

theorem invariant {i : Map A B} {j : Map C D} (e : Square i j) :
    BoundaryTest i ↔ BoundaryTest j :=
  ⟨fun h n => transport e (h n), fun h n => transport (swap e) (h n)⟩

/-- Both adjunctions and the change from ⊠ Δ[0] to horizontal embedding. -/
theorem second (P : Part A) (X : Double.{t}) (m n : Nat) :
    Lifts (boundaryMap m n) (restrict (boxMap P.into) X) ↔
      HasLift (rim n).into (restriction ((rim m).cross P).into X) := by
  apply Iff.trans ((restrictionSquare (compareBox P.into) X).symm.lifts _)
  apply Iff.trans (Double.transpose _ _ X)
  exact (interchange m n P X).trans (box_lift _ _ X).symm

theorem a22_level (X : Double.{t}) (m n : Nat) :
    Lifts (boundaryMap m n) (a22 X) ↔
      HasLift (rim n).into (restriction (generator m) X) :=
  second inner X m n

theorem a22 (X : Double.{t}) :
    RectangleTest (Double.a22 X) ↔ ∀ m, BoundaryTest (restriction (generator m) X) :=
  ⟨fun h m n => (a22_level X m n).mp (h m n),
   fun h m n => (a22_level X m n).mpr (h m n)⟩

theorem rs55 (X : Double.{t}) :
    RectangleTest (Double.rs55 X) ↔ ∀ m, BoundaryTest (restriction (generator m) X) :=
  (restriction_test X).trans (a22 X)

end RSTT.Simplicial.Transfer.Weighted
