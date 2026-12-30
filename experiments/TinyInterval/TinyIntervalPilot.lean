import BoundaryPilot
import DiamondPilot
import ReflectionPilot
import WalkingPilot

namespace TinyInterval.Pilot

open Cell

/-- An independent pair of coordinates at a square cell. -/
def square : Cell := ⟨2, 0⟩

def fst : Coord square := ⟨fun x => x.1.2, fun h => h.1.2⟩
def snd : Coord square := axis ⟨1, 0⟩

def Leq {P : Cell} (i j : Coord P) : Prop :=
  ∀ x, i.val x = true → j.val x = true

/-- Neither closed triangle contains the generic point of the square.
This is a failure of pointwise coverage in ambient cubical presheaves. -/
theorem no_cover : ¬ (Leq fst snd ∨ Leq snd fst) := by
  intro h
  cases h with
  | inl h => exact Bool.false_ne_true (h (((), true), false) rfl)
  | inr h => exact Bool.false_ne_true (h (((), false), true) rfl)

def sorted : Test (power interval) where
  holds P i := Leq i (axis P)
  restrict {_ _} f {_} h := fun x => h ((lift f).cube x)

/-- A test depending on the free interval coordinate detects a constant
family at true. This also exercises the backward implication of the section
criterion at the interval presheaf. -/
def top : Map interval interval where
  app _ _ := ⟨fun _ => true, fun _ => id⟩
  natural _ _ := rfl

theorem test_top : ¬ Test.Section (Test.transpose 1 sorted) top := by
  intro h
  have h' := (Test.transpose_section 1 sorted top).mp h
  have e := h' ⟨0, 0⟩ (axis ⟨0, 0⟩)
  exact Bool.false_ne_true (e ((), false) rfl)

def bot : Map interval interval where
  app _ _ := ⟨fun _ => false, fun _ => id⟩
  natural _ _ := rfl

theorem test_bot : Test.Section (Test.transpose 1 sorted) bot := by
  apply (Test.transpose_section 1 sorted bot).mpr
  intro P x a h
  exact (Bool.false_ne_true h).elim

end TinyInterval.Pilot
