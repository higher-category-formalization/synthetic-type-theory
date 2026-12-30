import Diagrams.Interval

/-!
# Comparison of the start display with RS (A.29)

The actual initial face of the Foundation simplex is identified with a
singleton. The target of the Leibniz exponential changes by the induced
isomorphism of pullbacks. The base arrow comes first in the pullback pair.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A}

def atEnd (A : Double) (i : Fin 2) : Hom (Double.power intervalObject A) A :=
  (uncurry (Hom.id _)).comp (pinAt _ i)

theorem at_curry (l : Hom (prod W intervalObject) A) (i : Fin 2) :
    (atEnd A i).comp (curry l) = l.comp (pinAt W i) :=
  congrArg (fun h => Hom.comp h (pinAt W i)) (uncurry_curry l)

/-- The commuting square in (A.28), before asking whether it is homotopy cartesian. -/
theorem square (p : Hom E A) :
    p.comp (atEnd E 0) = (atEnd A 0).comp (postAt intervalObject p) := rfl

abbrev Inputs (p : Hom E A) := Sec.context p (atEnd A 0)

/-- RS (A.29), with the factors in the order used by Sec.context. -/
def a29 (p : Hom E A) : Hom (Double.power intervalObject E) (Inputs p) :=
  Sec.extend (postAt intervalObject p) ⟨atEnd E 0, square p⟩

abbrev initialFace := horizontal (inclusion (faceInSimplex 1 1))

namespace Start

abbrev singleton := horiz (shape (face 1 1))

def pt (m : Nat) : singleton.level m 0 :=
  (Faces.single (d := 1) 1).comparison.toMap.app
    ⟨constAt 0, 1, rfl, fun _ => by change (0 : Fin 2) ≠ 1; decide⟩

theorem pt_unique {m n : Nat} (z : singleton.level m n) : pt m = z := by
  let c := (Faces.single (d := 1) 1).comparison
  refine Eq.trans ?_ (c.right z)
  apply congrArg c.toMap.app
  apply Subtype.ext
  apply Arrow.ext
  intro j
  obtain ⟨k,h,t⟩ := (c.inv.app z).property
  have e : k = 1 := h
  rw [e] at t
  exact ((show ∀ i : Fin 2, i ≠ 1 → 0 = i by decide) _ (t j))

/-- The arrow assigned to the included face is constant at the initial vertex. -/
theorem initial {m n : Nat} (z : singleton.level m n) :
    (horizontal (Simplex.iso 1).inv).app (initialFace.app z) = constAt 0 := by
  rw [← pt_unique z]
  exact Simplex.decode_encode _

def evalPt (A : Double) : Hom (Double.power singleton A) A where
  app {m n} z := z.app (top m n, pt m)
  nat {k l m n} i j z := by
    refine Eq.trans ?_ (z.nat i j (top m n, pt m))
    apply congrArg z.app
    exact Prod.ext rfl (pt_unique _)

def singletonPower (A : Double) : Double.Equiv (Double.power singleton A) A where
  hom := evalPt A
  inv := curry (fst A singleton)
  left {m n} z := by
    apply Hom.ext
    intro k l y
    refine (z.nat y.1.1 y.1.2 (top m n, pt m)).symm.trans ?_
    apply congrArg z.app
    exact Prod.ext rfl ((pt_unique _).symm.trans (pt_unique _))
  right z := A.id z

section Pullback
variable {B D U : Double} {q : Hom D B} {b : Hom U B} {a : Hom W A}

/-- Two comparisons with a common codomain equivalence induce one on pullbacks. -/
def change (s : Double.Equiv E D) (t : Double.Equiv W U) (c : Double.Equiv A B)
    (l : c.hom.comp p = q.comp s.hom) (h : c.hom.comp a = b.comp t.hom) :
    Double.Equiv (Sec.context p a) (Sec.context q b) where
  hom := Sec.extend (t.hom.comp (Sec.drop _ _)) ⟨s.hom.comp (Sec.var _ _).map,
    Hom.ext fun z => (Hom.at l _).symm.trans
      ((congrArg c.hom.app z.property).trans (Hom.at h _))⟩
  inv := Sec.extend (t.inv.comp (Sec.drop _ _)) ⟨s.inv.comp (Sec.var _ _).map,
    Hom.ext fun z => (c.left _).symm.trans ((congrArg c.inv.app
      ((Hom.at l _).trans ((congrArg q.app (s.right _)).trans
        (z.property.trans ((congrArg b.app (t.right _).symm).trans
          (Hom.at h _).symm))))).trans (c.left _))⟩
  left z := Subtype.ext (Prod.ext (t.left z.val.1) (s.left z.val.2))
  right z := Subtype.ext (Prod.ext (t.right z.val.1) (s.right z.val.2))

end Pullback

def lines (A : Double) : Double.Equiv (Double.power (horiz (shape (simplex 1))) A)
    (Double.power intervalObject A) := powerIso (liftIso (Simplex.iso 1)) A

/-- The name of an extension along the start inclusion consists of a base
arrow and a point over its source. -/
def inputs (p : Hom E A) : Double.Equiv (Extension.Parameters initialFace p) (Inputs p) :=
  change (singletonPower E) (lines A) (singletonPower A) rfl rfl

def compare (p : Hom E A) : Comparison (Extension.display initialFace p) (a29 p) :=
  ⟨lines E, inputs p, fun _ => rfl⟩

theorem test (p : Hom E A) :
    RectangleTest (Extension.display initialFace p) ↔ RectangleTest (a29 p) :=
  (compare p).test

end Start
end RSTT.Simplicial.Families.Covariant
