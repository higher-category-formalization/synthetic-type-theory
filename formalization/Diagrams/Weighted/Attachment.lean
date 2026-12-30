import Weighted.Retract

/-!
# Adjoining a simplex along an inner horn

The attachment is tested in each horizontal degree and vertically
paired with a boundary. A compatible map on the previous stage and
the entire vertical boundary then extends over the next stage.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v
variable {A : Space.{u}} {S P Q R : Part A} {d : Nat} {X : Double.{v}}

def Below (P Q : Part A) := ∀ {k} (a : A.level k), P.test a → Q.test a

theorem chain (h : Below P Q) (t : Below Q R) : Below P R := fun a p => t a (h a p)

def grow (h : Below P Q) (n : Nat) : Hom (Side.obj P n) (Side.obj Q n) :=
  ⟨fun a => ⟨a.val, Or.imp (h _) id a.property⟩, fun _ _ _ => rfl⟩

def Reach (S P : Part A) (X : Double.{v}) : Prop :=
  ∀ n (f : Hom (Side.obj S n) X), ∃ g : Hom (Side.obj P n) X,
    ∃ h : Below S P, g.comp (grow h n) = f

theorem start (S : Part A) (X : Double.{v}) : Reach S S X :=
  fun _ f => ⟨f,fun _ h => h,rfl⟩

theorem narrow (p : Reach S P X) (i : Below S Q) (j : Below Q P) : Reach S Q X := by
  intro n f
  obtain ⟨g,h,e⟩ := p n f
  exact ⟨g.comp (grow j n),i,e⟩

theorem finish (p : Reach S P X) (all : ∀ {k} (z : A.level k), P.test z) :
    BoundaryTest (restriction S.into X) := by
  intro n
  apply (Side.test S n X).mpr
  intro f
  obtain ⟨g,h,e⟩ := p n f
  let u : Hom (box A (standard n)) (Side.obj P n) :=
    ⟨fun z => ⟨z,.inl (all z.1)⟩,fun _ _ _ => rfl⟩
  exact ⟨g.comp u,e⟩

structure Cell (P Q : Part A) (j : Fin (d+1)) where
  lo : 0 < j.val
  hi : j.val < d
  le : Below P Q
  decide : ∀ {k} (z : A.level k), Decidable (P.test z)
  face : Map (standard d) A
  inj : ∀ {k} (a b : Arrow k d), face.app a = face.app b → a = b
  hit : ∀ {k} (a : Arrow k d), Q.test (face.app a)
  meet : ∀ {k} (a : Arrow k d), P.test (face.app a) ↔ (hornPart j).test a
  factor : ∀ {k} (z : A.level k), Q.test z → ¬ P.test z → {a : Arrow k d // face.app a = z}

namespace Cell
variable {j : Fin (d+1)} (c : Cell P Q j) (n : Nat)

def includeNew : Hom (rectangle d n) (Side.obj Q n) where
  app z := ⟨(c.face.app z.1,z.2),.inl (c.hit z.1)⟩
  nat a _ z := Subtype.ext (Prod.ext (c.face.nat a z.1) rfl)

def common : Hom (Side.obj (hornPart j) n) (Side.obj P n) where
  app z := ⟨(c.face.app z.val.1,z.val.2),Or.imp (c.meet _).mpr id z.property⟩
  nat a _ z := Subtype.ext (Prod.ext (c.face.nat a z.val.1) rfl)

def cover : Cover (c.common n) (Side.into (hornPart j) n)
    (grow c.le n) (c.includeNew n) where
  agree := rfl
  left _ _ e := Subtype.ext (congrArg (fun z => z.val) e)
  right a b h := by
    have e := congrArg Subtype.val h
    exact Prod.ext (c.inj _ _ (congrArg (fun z => z.1) e)) (congrArg (fun z => z.2) e)
  meet a b h := by
    have e : a.val = (c.face.app b.1,b.2) := congrArg Subtype.val h
    have t := a.property
    rw [e] at t
    exact ⟨⟨b, Or.imp (c.meet _).mp id t⟩,Subtype.ext e.symm,rfl⟩
  split z := by
    letI := c.decide z.val.1
    by_cases h : P.test z.val.1 ∨ misses z.val.2
    · exact .inl ⟨⟨z.val,h⟩,rfl⟩
    · let a := c.factor z.val.1 (z.property.resolve_right (fun y => h (.inr y)))
        (fun y => h (.inl y))
      exact .inr ⟨(a.val,z.val.2),Subtype.ext (Prod.ext a.property rfl)⟩

include c in
theorem attach (h : HornTest X) (t : Reach S P X) : Reach S Q X := by
  intro n f
  obtain ⟨g,v,e⟩ := t n f
  have w := (Side.test _ _ X).mp (h d j c.lo c.hi n)
  obtain ⟨b,a⟩ := w (g.comp (c.common n))
  obtain ⟨k,l,_,_⟩ := (c.cover n).universal a.symm
  exact ⟨k,chain v c.le,(congrArg (fun y => Hom.comp y (grow v n)) l).trans e⟩

end Cell
end RSTT.Simplicial.Transfer.Weighted
