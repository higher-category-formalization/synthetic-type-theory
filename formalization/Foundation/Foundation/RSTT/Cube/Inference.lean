import Foundation.RSTT.Cube.Substitution

/-!
# Sort inference for points

Figure 1 determines the sort of every well-typed point from its syntax.
Projections inspect only the outer constructor of a cube. No comparison
of atomic sorts or other signature symbols is needed.
-/
namespace RSTT

variable {S : Signature} {m n : Nat}

/-- Synthesize a cube, failing if a projection has a non-product input
or a subexpression fails to type. -/
def Point.infer? (Ξ : CubeCtx S n) : Point S n → Option (Cube S)
  | .var i => some (Ξ i)
  | .unit => some .unit
  | .pair s t =>
    match Point.infer? Ξ s, Point.infer? Ξ t with
    | some I, some J => some (.prod I J)
    | _, _ => none
  | .fst t =>
    match Point.infer? Ξ t with
    | some (.prod I _) => some I
    | _ => none
  | .snd t =>
    match Point.infer? Ξ t with
    | some (.prod _ J) => some J
    | _ => none
  | .const c => some (.atom (S.sort c))

variable {Ξ : CubeCtx S n} {p : Point S n} {I : Cube S}

theorem Typed.infer (d : Typed Ξ p I) : p.infer? Ξ = some I := by
  induction d <;> simp [Point.infer?, *]

namespace Point

theorem infer?_sound (h : p.infer? Ξ = some I) : Typed Ξ p I := by
  induction p generalizing I with
  | var i => rw [infer?] at h; cases h; exact .var i
  | unit => rw [infer?] at h; cases h; exact .unit
  | const c => rw [infer?] at h; cases h; exact .const c
  | pair s t ih jh =>
    rw [infer?] at h
    split at h <;> cases h
    exact .pair (ih (by assumption)) (jh (by assumption))
  | fst t ih =>
    rw [infer?] at h
    split at h <;> cases h
    exact .fst (ih (by assumption))
  | snd t ih =>
    rw [infer?] at h
    split at h <;> cases h
    exact .snd (ih (by assumption))

theorem infer?_eq_some : p.infer? Ξ = some I ↔ Typed Ξ p I :=
  ⟨infer?_sound, Typed.infer⟩

theorem infer?_eq_none : p.infer? Ξ = none ↔ ∀ I, ¬ Typed Ξ p I := by
  constructor
  · intro h I d
    have e := d.infer
    rw [h] at e
    cases e
  · intro h
    cases e : p.infer? Ξ with
    | none => rfl
    | some I => exact False.elim (h I (infer?_sound e))

/-- A typed substitution preserves both successful and failed inference. -/
theorem infer?_subst {Υ : CubeCtx S m} {σ : PSub S m n}
    (p : Point S m) (hσ : TypedSub Υ Ξ σ) : (p.subst σ).infer? Ξ = p.infer? Υ := by
  induction p with
  | var i => exact (hσ i).infer
  | _ => simp [subst, infer?, *]

end Point

end RSTT
