import MRsk.Elaboration

/-!
# Checking a proposed translation against the current input

A proposal contains data only. Neither the input bytes nor the theory,
the names of the roots, the order of the ends, or the permitted arity
are supplied by the proposal as checking parameters.
-/
namespace MRsk

structure Artifact where
  source : Source
  program : Program

def decode (b : Bytes) : Option Source := do
  let s ← String.fromUTF8? b.shape
  let h ← String.fromUTF8? b.hom
  let i ← String.fromUTF8? b.identity
  return ⟨s.toList, h.toList, i.toList⟩

private theorem roundtrip (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  split
  · rfl
  · exact False.elim (‹¬ s.toUTF8.IsValidUTF8› s.isValidUTF8)

theorem decode_bytes (s : Source) : decode s.bytes = some s := by
  simp only [decode, Source.bytes, roundtrip, Option.bind_eq_bind, Option.bind,
    Option.pure_def, String.toList_ofList]

/-- Untrusted proposal. Reversed endpoints can get this far. -/
def generate (b : Bytes) : Option Artifact := do
  let s ← decode b
  let p ← elaborate s
  return ⟨s, p⟩

/-- Compare *all* bytes including the dependencies and ignored comments.
Elaborate again, then check the independent ordered-boundary contract. -/
def replay (current : Bytes) (a : Artifact) : Bool :=
  decide (current = a.source.bytes) &&
  decide (elaborate a.source = some a.program) &&
  (check a.program).isSome

theorem replay_iff (current : Bytes) (a : Artifact) :
    replay current a = true ↔ current = a.source.bytes ∧
      elaborate a.source = some a.program ∧ (check a.program).isSome = true := by
  simp only [replay, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem reject_stale {current : Bytes} {a : Artifact} (e : current ≠ a.source.bytes) :
    replay current a = false := by
  simp [replay, e]

/-- The certificate binds the current bytes, parsed names, nameless
program and actual RSTT typing and computation derivations. -/
structure Verified (current : Bytes) (a : Artifact) where
  fresh : current = a.source.bytes
  reading : Elaborates a.source a.program
  checked : Checked a.program

def replay_sound {current : Bytes} {a : Artifact} (ok : replay current a = true) :
    Verified current a :=
  let h := (replay_iff current a).mp ok
  ⟨h.1, elaborate_sound h.2.1, check_sound h.2.2⟩

/-- Successful replay fixes the branches before diagonal substitution.
In particular it is impossible to justify the opposite assignment just
because the use in id-hom passes the same variable twice. -/
theorem Verified.assignment {current : Bytes} {a : Artifact} (v : Verified current a) :
    ∃ r : ProgramSyntax, Parsed (.ofList a.source.shape) (.ofList a.source.hom)
        (.ofList a.source.identity) r ∧ Scope r ∧
      r.hom.leftValue = r.hom.leftParam ∧ r.hom.rightValue = r.hom.rightParam ∧
      r.identity.body = r.identity.param := by
  obtain ⟨r,h,b⟩ := v.reading
  refine ⟨r,h,b.scope,?_,?_,b.body⟩
  · rw [b.left, v.checked.left_eq]
    rfl
  · rw [b.right, v.checked.right_eq]
    rfl

/-- Full specification in terms of the declarative reading and the
fixed ordered judgment, without running a parser or a checker. -/
theorem replay_spec (current : Bytes) (a : Artifact) :
    replay current a = true ↔ current = a.source.bytes ∧ Elaborates a.source a.program ∧
      a.program.left = 1 ∧ a.program.right = 0 ∧ a.program.body = 0 := by
  rw [replay_iff, check_iff]
  exact and_congr_right fun _ => and_congr ⟨elaborate_sound, Elaborates.elaborate_eq⟩ Iff.rfl

theorem Verified.generated {current : Bytes} {a : Artifact} (v : Verified current a) :
    generate current = some a := by
  rw [v.fresh]
  simp [generate, decode_bytes, v.reading.elaborate_eq]

theorem Verified.unique {current : Bytes} {a b : Artifact} (v : Verified current a)
    (w : Verified current b) : a = b :=
  Option.some.inj (v.generated.symm.trans w.generated)

end MRsk
