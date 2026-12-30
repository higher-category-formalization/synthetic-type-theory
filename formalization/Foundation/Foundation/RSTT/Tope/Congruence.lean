import Foundation.RSTT.Tope.Derivation

/-!
# Congruence derived from Figure 2

Only the elimination rule for the equality tope is needed to transport
along an equality. Point typing is unique, so the cube suppressed in an
equality is recovered from the expression being transported.
-/
namespace RSTT.Deriv

variable {S : Signature} {T : Theory S} {m n : Nat}
  {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {I J : Cube S}
  {s s' t t' : Point S n}

/-- Regularity and uniqueness fix the sort of the other endpoint. -/
theorem rightTyped (e : Deriv T Ξ Φ (.eq s t)) (hs : Typed Ξ s I) :
    Typed Ξ t I := by
  obtain ⟨_, a, b⟩ := e.form.eq_sides
  exact a.unique hs ▸ b

/-- Use the motive `x[s] ≡ x[z]`, keeping the left side constant under z. -/
def pointCongr {x : Point S (n+1)} (hx : Typed (Ξ.push I) x J)
    (hs : Typed Ξ s I) (e : Deriv T Ξ Φ (.eq s t)) :
    Deriv T Ξ Φ (.eq (x.subst (.single s)) (x.subst (.single t))) := by
  have d := hx.subst (.single hs)
  have motive := Form.eq (d.subst (.weaken Ξ I)) hx
  have fromS : Deriv T Ξ Φ ((Tope.eq ((x.subst (.single s)).subst .weaken) x).inst s) := by
    simp only [Tope.inst, Tope.subst, Point.weaken_single]
    exact .refl d
  have out := substEq hs (e.rightTyped hs) e motive fromS
  simp only [Tope.inst, Tope.subst, Point.weaken_single] at out
  exact out

/-- Reduce simultaneous replacement to one fresh point at a time.
At step `j`, ρ leaves a hole for the current entry. The entries before
it already use τ and the later entries still use σ. -/
def substSteps {Υ : CubeCtx S m} {σ τ : PSub S m n}
    (P : PSub S m n → Tope S n) (hσ : TypedSub Υ Ξ σ)
    (eqs : ∀ i, Deriv T Ξ Φ (.eq (σ i) (τ i))) (initial : Deriv T Ξ Φ (P σ))
    (step : ∀ (j : Fin m) {ρ : PSub S m (n+1)}, TypedSub Υ (Ξ.push (Υ j)) ρ →
      Deriv T Ξ Φ (P (PSub.comp ρ (.single (σ j)))) →
      Deriv T Ξ Φ (P (PSub.comp ρ (.single (τ j))))) :
    Deriv T Ξ Φ (P τ) := by
  let mix (k : Nat) : PSub S m n := fun i => if i.val < k then τ i else σ i
  let rec go : (k : Nat) → k ≤ m → Deriv T Ξ Φ (P (mix k))
    | 0, _ => by
      have h : mix 0 = σ := by funext i; simp [mix]
      rw [h]
      exact initial
    | k+1, h => by
      let j : Fin m := ⟨k, h⟩
      let ρ : PSub S m (n+1) := fun i =>
        if i = j then .var 0 else (mix k i).subst .weaken
      have hρ : TypedSub Υ (Ξ.push (Υ j)) ρ := by
        intro i
        unfold ρ
        split
        · subst i; exact .var 0
        · apply Typed.subst _ (.weaken Ξ (Υ j))
          unfold mix
          split
          · exact (eqs i).rightTyped (hσ i)
          · exact hσ i
      have before : PSub.comp ρ (.single (σ j)) = mix k := by
        funext i
        by_cases e : i = j
        · subst i; simp [PSub.comp, ρ, mix, Point.subst, j]
        · simp only [PSub.comp, ρ, ite_eq_right e, Point.weaken_single]
      have after : PSub.comp ρ (.single (τ j)) = mix (k+1) := by
        funext i
        by_cases e : i = j
        · subst i; simp [PSub.comp, ρ, mix, Point.subst, j]
        · have ne : i.val ≠ k := fun he => e (Fin.ext he)
          have lt : i.val < k ↔ i.val < k+1 :=
            ⟨Nat.lt_succ_of_lt, fun u => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u) ne⟩
          simp only [PSub.comp, ρ, ite_eq_right e, Point.weaken_single, mix, lt]
      have advance := step j hρ
      rw [before, after] at advance
      exact advance (go k (Nat.le_of_succ_le h))
  have last : mix m = τ := by funext i; simp [mix, i.isLt]
  have out := go m (Nat.le_refl _)
  rw [last] at out
  exact out

/-- Substituting pointwise equal tuples in a typed point gives equal points. -/
def substCongr {Υ : CubeCtx S m} {p : Point S m} {σ τ : PSub S m n}
    (hp : Typed Υ p I) (hσ : TypedSub Υ Ξ σ)
    (eqs : ∀ i, Deriv T Ξ Φ (.eq (σ i) (τ i))) :
    Deriv T Ξ Φ (.eq (p.subst σ) (p.subst τ)) := by
  refine substSteps (fun θ => .eq (p.subst σ) (p.subst θ)) hσ eqs (.refl (hp.subst hσ)) ?_
  intro j ρ hρ d
  have step := pointCongr (hp.subst hρ) (hσ j) (eqs j)
  rw [Point.subst_comp, Point.subst_comp] at step
  exact .trans d step

def pairCongr (hs : Typed Ξ s I) (ht : Typed Ξ t J)
    (e : Deriv T Ξ Φ (.eq s s')) (f : Deriv T Ξ Φ (.eq t t')) :
    Deriv T Ξ Φ (.eq (.pair s t) (.pair s' t')) := by
  have a := pointCongr (.pair (.var 0) (ht.subst (.weaken Ξ I))) hs e
  have b := pointCongr (.pair ((e.rightTyped hs).subst (.weaken Ξ J)) (.var 0)) ht f
  simp only [Point.subst, PSub.single_zero, Point.weaken_single] at a b
  exact .trans a b

def fstCongr (hs : Typed Ξ s (.prod I J)) (e : Deriv T Ξ Φ (.eq s t)) :
    Deriv T Ξ Φ (.eq (.fst s) (.fst t)) :=
  pointCongr (x := .fst (.var 0)) (.fst (.var 0)) hs e

def sndCongr (hs : Typed Ξ s (.prod I J)) (e : Deriv T Ξ Φ (.eq s t)) :
    Deriv T Ξ Φ (.eq (.snd s) (.snd t)) :=
  pointCongr (x := .snd (.var 0)) (.snd (.var 0)) hs e

private theorem relTyped {r : S.Rel} (d : Deriv T Ξ Φ (.rel r s t)) :
    Typed Ξ s (.atom (S.domain r)) ∧ Typed Ξ t (.atom (S.domain r)) := by
  cases d.form with
  | rel _ a b => exact ⟨a, b⟩

def relCongrLeft (r : S.Rel) (e : Deriv T Ξ Φ (.eq s s'))
    (d : Deriv T Ξ Φ (.rel r s t)) : Deriv T Ξ Φ (.rel r s' t) := by
  have ht := d.relTyped.2.subst (.weaken Ξ (.atom (S.domain r)))
  have h := Form.rel r (.var 0) ht
  have out := substEq d.relTyped.1 (e.rightTyped d.relTyped.1) e h
  simp only [Tope.inst, Tope.subst, Point.subst, PSub.single_zero, Point.weaken_single] at out
  exact out d

def relCongrRight (r : S.Rel) (f : Deriv T Ξ Φ (.eq t t'))
    (d : Deriv T Ξ Φ (.rel r s t)) : Deriv T Ξ Φ (.rel r s t') := by
  have hs := d.relTyped.1.subst (.weaken Ξ (.atom (S.domain r)))
  have h := Form.rel r hs (.var 0)
  have out := substEq d.relTyped.2 (f.rightTyped d.relTyped.2) f h
  simp only [Tope.inst, Tope.subst, Point.subst, PSub.single_zero, Point.weaken_single] at out
  exact out d

/-- Transport a proof of a binary relation along equalities of both arguments. -/
def relCongr (r : S.Rel) (e : Deriv T Ξ Φ (.eq s s'))
    (f : Deriv T Ξ Φ (.eq t t')) (d : Deriv T Ξ Φ (.rel r s t)) :
    Deriv T Ξ Φ (.rel r s' t') :=
  relCongrRight r f (relCongrLeft r e d)

end RSTT.Deriv
