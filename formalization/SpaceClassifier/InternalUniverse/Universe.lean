import Diagrams.Display

/-!
# Small families on rectangles

A code at (m,n) records small fibers, with restriction maps, over the
whole representable rectangle. Pulling back a code precomposes its indices.
The generic family carries an element over the top simplex of the code.
-/

namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double

universe u v w r s
variable {m n k l : Nat}

/-- A specified small presentation of each fiber. No compatibility of
these choices with restriction maps is assumed. -/
structure Presentation {E : Double.{v}} {P : Double.{w}} (p : Hom E P) where
  Slot : ∀ {m n}, P.level m n → Type u
  read : ∀ {m n} (y : P.level m n), Slot y → E.level m n
  over : ∀ {m n} (y : P.level m n) (x), p.app (read y x) = y
  write : ∀ {m n} (y : P.level m n) (e : E.level m n), p.app e = y → Slot y
  read_write : ∀ {m n} (y : P.level m n) (e h), read y (write y e h) = e
  inj : ∀ {m n} (y : P.level m n) {x x'}, read y x = read y x' → x = x'

structure Code (m n : Nat) where
  slot : ∀ {k l}, (rectangle m n).level k l → Type u
  res : ∀ {k l i j} (a : Arrow i k) (b : Arrow j l)
    (z : (rectangle m n).level k l), slot z → slot ((rectangle m n).pull a b z)
  id : ∀ {k l} (z : (rectangle m n).level k l) (x), res (.id k) (.id l) z x = x
  comp : ∀ {k l i j r s} (a : Arrow i k) (b : Arrow j l)
    (c : Arrow r i) (d : Arrow s j) (z : (rectangle m n).level k l) (x),
    res c d ((rectangle m n).pull a b z) (res a b z x) = res (a.comp c) (b.comp d) z x

def Code.pull (a : Arrow k m) (b : Arrow l n) (F : Code m n) : Code k l where
  slot z := F.slot ((post a b).app z)
  res c d z := F.res c d ((post a b).app z)
  id z := F.id ((post a b).app z)
  comp c d e f z := F.comp c d e f ((post a b).app z)

/-- The type of codes is one level larger than its slots. -/
def U : Double.{u+1} where
  level := Code.{u}
  pull := Code.pull
  id _ := rfl
  comp _ _ _ _ _ := rfl

def Total : Double.{u+1} where
  level m n := Σ F : Code.{u} m n, F.slot (top m n)
  pull a b z := ⟨z.1.pull a b, z.1.res a b (top _ _) z.2⟩
  id z := congrArg (Sigma.mk z.1) (z.1.id _ _)
  comp a b c d z :=
    congrArg (Sigma.mk (z.1.pull (a.comp c) (b.comp d))) (z.1.comp a b c d (top _ _) z.2)

def generic : Hom Total.{u} U.{u} := ⟨fun z => z.1, fun _ _ _ => rfl⟩

/-- Every display with small total space has a direct presentation, even
if the parameter object lives at an unrelated level. -/
def direct {E : Double.{v}} {P : Double.{w}} (p : Hom E P) : Presentation.{v} p where
  Slot {m n} y := {e : E.level m n // p.app e = y}
  read _ e := e.val
  over _ e := e.property
  write _ e h := ⟨e,h⟩
  read_write _ _ _ := rfl
  inj := by intro m n y x x' h; exact Subtype.ext h

/-- `Total` itself is large. The second projection gives small slots. -/
def small : Presentation.{u} generic.{u} where
  Slot F := F.slot (top _ _)
  read F x := ⟨F,x⟩
  over _ _ := rfl
  write _ x h := h ▸ x.2
  read_write F x h := by
    obtain ⟨F',x⟩ := x
    change F' = F at h
    cases h
    rfl
  inj := by intro m n y x x' h; exact eq_of_heq (Sigma.mk.inj h).2

end RSTT.Simplicial.Families.Universe
