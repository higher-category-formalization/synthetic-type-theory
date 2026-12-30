import Simplicial.Power

/-!
# Lifting tests on powers

We express the lifting condition against all rectangle boundaries and
transpose each such test to a compatible pair of maps into X. This gives
the first step of the argument in RS A.21 inside the presheaf calculus.
-/
namespace RSTT.Simplicial.Transfer.Double
universe u v w z t s r

variable {A : Double.{u}} {B : Double.{v}} {C : Double.{w}} {D : Double.{z}} {X : Double.{t}}
  {U : Double.{s}} {V : Double.{r}}

def Lifts (b : Hom A B) (p : Hom C D) : Prop :=
  ∀ (f : Hom A C) (g : Hom B D), p.comp f = g.comp b →
  ∃ l : Hom B C, l.comp b = f ∧ p.comp l = g

def Invertible (p : Hom A B) : Prop :=
  ∃ r : Hom B A, r.comp p = .id A ∧ p.comp r = .id B

theorem Hom.at {f g : Hom A B} (h : f = g) {m n} (z : A.level m n) :
    f.app z = g.app z := congrArg (fun k : Hom A B => k.app z) h

theorem Invertible.lifts {p : Hom C D} (h : Invertible p) (b : Hom A B) : Lifts b p := by
  obtain ⟨r, l, k⟩ := h
  intro f g e
  refine ⟨r.comp g, Hom.ext ?_, Hom.ext fun z => Hom.at k (g.app z)⟩
  intro i j z
  exact (congrArg r.app (Hom.at e z).symm).trans (Hom.at l (f.app z))

theorem Comparison.transport {i : Hom C D} {j : Hom U V} (e : Comparison i j)
    {b : Hom A B} (h : Lifts b i) : Lifts b j := by
  intro f g l
  have q : i.comp (e.source.inv.comp f) = (e.target.inv.comp g).comp b :=
    Hom.ext fun z => (e.symm.comm (f.app z)).symm.trans (congrArg e.target.inv.app (Hom.at l z))
  obtain ⟨a, t, s⟩ := h _ _ q
  refine ⟨e.source.hom.comp a, Hom.ext ?_, Hom.ext ?_⟩
  · intro m n z
    exact (congrArg e.source.hom.app (Hom.at t z)).trans (e.source.right _)
  · intro m n z
    exact (e.comm (a.app z)).symm.trans
      ((congrArg e.target.hom.app (Hom.at s z)).trans (e.target.right _))

theorem Comparison.lifts {i : Hom C D} {j : Hom U V} (e : Comparison i j) (b : Hom A B) :
    Lifts b i ↔ Lifts b j := ⟨e.transport, e.symm.transport⟩

/-- Tensoring two maps contravariantly in the lifting equation. The
compatible pair presents a map out of the pushout. -/
def Extends (b : Hom A B) (i : Hom C D) (X : Double.{t}) : Prop :=
  ∀ (f : Hom (prod A D) X) (g : Hom (prod B C) X),
    f.comp (tensor (.id A) i) = g.comp (tensor b (.id C)) →
  ∃ l : Hom (prod B D) X, l.comp (tensor b (.id D)) = f ∧ l.comp (tensor (.id B) i) = g

theorem curry_parameter (b : Hom A B) (f : Hom (prod B D) X) :
    curry (f.comp (tensor b (.id D))) = (curry f).comp b :=
  Hom.ext fun z => Hom.ext fun y =>
    congrArg f.app (Prod.ext (b.nat y.1.1 y.1.2 z) rfl)

theorem transpose (b : Hom A B) (i : Hom C D) (X : Double.{t}) :
    Lifts b (restrict i X) ↔ Extends b i X := by
  constructor
  · intro h f g e
    obtain ⟨l, t, s⟩ := h (curry f) (curry g) ((congrArg curry e).trans (curry_parameter b g))
    refine ⟨uncurry l, ?_, ?_⟩
    · exact (congrArg uncurry t).trans (uncurry_curry f)
    · exact (congrArg uncurry s).trans (uncurry_curry g)
  · intro h f g e
    obtain ⟨l, t, s⟩ := h (uncurry f) (uncurry g) (congrArg uncurry e)
    refine ⟨curry l, ?_, ?_⟩
    · exact (curry_parameter b l).symm.trans ((congrArg curry t).trans (curry_uncurry f))
    · exact (congrArg curry s).trans (curry_uncurry g)

def misses {m d : Nat} (a : Arrow m d) : Prop := ∃ k, ∀ i, a i ≠ k

theorem misses_comp {k m d : Nat} {a : Arrow m d} (h : misses a) (b : Arrow k m) :
    misses (a.comp b) := by
  obtain ⟨j,p⟩ := h
  exact ⟨j,fun i => p (b i)⟩

/-- The union of the horizontal and vertical boundary of a representable. -/
def wall (m n : Nat) : Double where
  level k l := {z : Arrow k m × Arrow l n // misses z.1 ∨ misses z.2}
  pull a b z := ⟨(z.val.1.comp a,z.val.2.comp b), Or.imp
      (fun h => misses_comp h a) (fun h => misses_comp h b) z.property⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

def boundaryMap (m n : Nat) : Hom (wall m n) (rectangle m n) :=
  ⟨fun z => z.val, fun _ _ _ => rfl⟩

def RectangleTest (p : Hom A B) : Prop := ∀ m n, Lifts (boundaryMap m n) p

theorem Comparison.test {i : Hom C D} {j : Hom U V} (e : Comparison i j) :
    RectangleTest i ↔ RectangleTest j :=
  ⟨fun h m n => (e.lifts _).mp (h m n), fun h m n => (e.lifts _).mpr (h m n)⟩

theorem restriction_test (X : Double.{t}) : RectangleTest (rs55 X) ↔ RectangleTest (a22 X) :=
  (compare55 X).test

theorem a22_test (X : Double.{t}) :
    RectangleTest (a22 X) ↔ ∀ m n, Extends (boundaryMap m n) (boxMap innerIncl) X :=
  ⟨fun h m n => (transpose _ _ _).mp (h m n), fun h m n => (transpose _ _ _).mpr (h m n)⟩

end RSTT.Simplicial.Transfer.Double
