import MRsk

/-! Small kernel reductions, independent of the on-disk regression tests. -/
namespace MRsk.Tests
open Pinned

local macro "chars% " s:str : term => return Lean.quote s.getString.toList

/-- Separate alpha-renamings in the three different scopes. -/
def renamed : Source := ⟨
  chars% "#def Δ¹ : 2 → TOPE := \\ u → TOP",
  chars% "#def hom (B : U) (a b : B) : U := (i : Δ¹) → B [i ≡ 0₂ ↦ a, i ≡ 1₂ ↦ b]",
  chars% "#def id-hom (C : U) (z : C) : hom C z z := \\ j → z"⟩

theorem renamed_ok : replay renamed.bytes ⟨renamed, program⟩ = true :=
  (replay_iff _ _).mpr ⟨rfl, by rfl, rfl⟩

example : Verified renamed.bytes ⟨renamed, program⟩ := replay_sound renamed_ok

def reversed : Source := { renamed with
  hom := chars% "#def hom (B : U) (a b : B) : U := (i : Δ¹) → B [i ≡ 0₂ ↦ b, i ≡ 1₂ ↦ a]" }

/-- A valid pair of names resolves. Its order fails the independent specification. -/
example : elaborate reversed = some ⟨0,1,0⟩ := by rfl

example : replay reversed.bytes ⟨reversed, ⟨0,1,0⟩⟩ = false := by
  rw [Bool.eq_false_iff, Ne, replay_iff]
  exact fun h => Bool.false_ne_true h.2.2

example : replay reversed.bytes ⟨reversed, program⟩ = false := by
  rw [Bool.eq_false_iff, Ne, replay_iff]
  intro h
  have e : elaborate reversed = some ⟨0,1,0⟩ := by rfl
  have bad := (Option.some.inj (e.symm.trans h.2.1))
  exact absurd (congrArg Program.left bad) (by decide)

end MRsk.Tests
