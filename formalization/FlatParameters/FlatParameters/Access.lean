import FlatParameters.Support
import LICSModes.Inputs

/-! Compare variable availability in the two judgments, including
arbitrary lock suffixes, indices and previously divided contexts. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b d r x y f p : Expr} {i j : Nat}

theorem lookup_exists {g : TT.Context} (h : i < g.length) :
    ∃ a, lookup g i = some a := by
  induction g generalizing i with
  | nil => cases h
  | cons a g k =>
    cases i with
    | zero => exact ⟨_,rfl⟩
    | succ i =>
      obtain ⟨b,t⟩ := k (Nat.lt_of_succ_lt_succ h)
      exact ⟨b.wk 0,by rw [lookup,t]; rfl⟩

theorem variable_iff {Δ : LICS.Ctx Γ.types.length} (h : Γ.SameUse Δ)
    (k : Fin Γ.types.length) (μ : Mode) :
    (∃ a, Judges (Γ.lock μ) (.var k.val) a) ↔
    (∃ T, LICS.Derives (Δ.lock μ) (.tm (.var k) T)) := by
  constructor
  · rintro ⟨a,d⟩
    obtain ⟨_,v⟩ := d.access rfl
    exact ⟨_,.var ((h.lock μ k plain).mp v)⟩
  · rintro ⟨T,d⟩
    obtain ⟨a,p⟩ := lookup_exists k.isLt
    exact ⟨a,.var ⟨p,k.isLt,(h.lock μ k plain).mpr (LICS.variable_access d)⟩⟩

/-- For a TT type variable the admissibility of the representing type
is exactly availability under flat in the corresponding LICS context. -/
theorem repr_iff {Δ : LICS.Ctx Γ.types.length} (h : Γ.SameUse Δ)
    (k : Fin Γ.types.length) (t : lookup Γ.types k.val = some (.univ i)) :
    Judges Γ (.one .repr (.var k.val)) (.univ i) ↔
    (∃ T, LICS.Derives (Δ.lock flat) (.tm (.var k) T)) := by
  constructor
  · intro u
    exact (variable_iff h k flat).mp ⟨_,.var ⟨t,u.restricted rfl⟩⟩
  · intro v
    obtain ⟨_,d⟩ := (variable_iff h k flat).mpr v
    exact .reprT (.var ⟨t,d.access rfl⟩)

theorem newest_iff (Γ : Env) (μ : Mode) (i : Nat) :
    Judges (Γ.snoc μ (.univ i)) (.one .repr (.var 0)) (.univ i) ↔ μ = flat := by
  have s : Γ.SameUse Γ.frame := fun _ _ => Iff.rfl
  have z := repr_iff (s.snoc μ .one (.univ i)) ⟨0, Nat.zero_lt_succ _⟩ (i:=i) rfl
  change Judges _ _ _ ↔ ∃ T, LICS.Derives ((Γ.frame.snoc μ .one).lock flat) (.tm (.var 0) T) at z
  rw [z, LICS.available]
  simp [LICS.Mode.Cell]

end RSTT.FlatParameters
