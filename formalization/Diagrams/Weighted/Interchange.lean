import Weighted.Walls

/-!
# Interchange of the two pushout products

For a horizontal inclusion P ⊆ A, a point belongs to the common domain
if the horizontal ordinal misses a vertex, the vertical ordinal misses
a vertex, or the point of A belongs to P. The two pushout presentations
group these three conditions in different orders.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v

variable {A : Space.{u}} (m n : Nat) (P : Part A)

abbrev sides := Side.obj ((rim m).cross P) n
abbrev inside := Side.into ((rim m).cross P) n

namespace Cartesian

def left : Hom (prod (wall m n) (horiz A)) (sides m n P) where
  app z := ⟨((z.1.val.1,z.2),z.1.val.2), Or.imp Or.inl id z.1.property⟩
  nat _ _ _ := rfl

def right : Hom (prod (rectangle m n) (horiz P.obj)) (sides m n P) where
  app z := ⟨((z.1.1,z.2.val),z.1.2), Or.inl (Or.inr z.2.property)⟩
  nat _ _ _ := rfl

def cover : Cover (tensor (.id (wall m n)) (horizontal P.into))
    (tensor (boundaryMap m n) (.id (horiz P.obj))) (left m n P) (right m n P) where
  agree := rfl
  left a b h := by
    have e := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (Prod.ext (congrArg (fun z => z.1.1) e)
      (congrArg (fun z => z.2) e))) (congrArg (fun z => z.1.2) e)
  right a b h := by
    have e := congrArg Subtype.val h
    exact Prod.ext (Prod.ext (congrArg (fun z => z.1.1) e)
      (congrArg (fun z => z.2) e)) (Subtype.ext (congrArg (fun z => z.1.2) e))
  meet a b h := by
    have e := congrArg Subtype.val h
    exact ⟨(a.1,b.2), Prod.ext rfl (congrArg (fun z => z.1.2) e).symm,
      Prod.ext (Prod.ext (congrArg (fun z => z.1.1) e) (congrArg (fun z => z.2) e)) rfl⟩
  split z := by
    letI := decideMisses z.val.1.1
    letI := decideMisses z.val.2
    by_cases h : misses z.val.1.1 ∨ misses z.val.2
    · exact .inl ⟨(⟨(z.val.1.1,z.val.2),h⟩,z.val.1.2), rfl⟩
    · have k : P.test z.val.1.2 := by
        rcases z.property with ((u|u)|u)
        · exact False.elim (h (.inl u))
        · exact u
        · exact False.elim (h (.inr u))
      exact .inr ⟨((z.val.1.1,z.val.2),⟨z.val.1.2,k⟩),rfl⟩

def into := (repack m n A).inv.comp (inside m n P)

theorem fills (X : Double.{v}) :
    Fills (into m n P) X ↔ Extends (boundaryMap m n) (horizontal P.into) X :=
  (cover m n P).fills _ X

theorem repacked (X : Double.{v}) :
    Fills (into m n P) X ↔ Fills (inside m n P) X := by
  constructor
  · intro t f
    obtain ⟨g,e⟩ := t f
    exact ⟨g.comp (repack m n A).inv,e⟩
  · intro t f
    obtain ⟨g,e⟩ := t f
    exact ⟨g.comp (repack m n A).hom,e⟩

end Cartesian


theorem interchange (X : Double.{v}) :
    Extends (boundaryMap m n) (horizontal P.into) X ↔
      ExtendsBox ((rim m).cross P).into (rim n).into X :=
  (Cartesian.fills m n P X).symm.trans
    ((Cartesian.repacked m n P X).trans ((Side.cover ((rim m).cross P) n).fills (inside m n P) X))

end RSTT.Simplicial.Transfer.Weighted
