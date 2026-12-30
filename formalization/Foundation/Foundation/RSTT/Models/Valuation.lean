import Foundation.RSTT.Tope.Derivation

/-!
# Set-valued soundness of the first two layers

A signature is interpreted in a carrier with a predicate for each atomic
sort. Terminal and product cubes use tagged trees. This lets us evaluate
raw syntax by recursion and establish sorting separately. The result
only interprets the point and tope judgments. It makes no assumptions
about dependent types or extension types.
-/

namespace RSTT

universe u
variable {S : Signature} {n m : Nat}

/-- Data for interpreting the symbols, prior to checking the laws. -/
structure Interpretation (S : Signature) where
  Carrier : Type u
  sort : S.Atom → Carrier → Prop
  const : S.Const → Carrier
  sorted : ∀ c, sort (S.sort c) (const c)
  rel : S.Rel → Carrier → Carrier → Prop

namespace Interpretation

inductive Val (α : Type u) where
  | atom (x : α)
  | unit
  | pair (x y : Val α)

variable (M : Interpretation S)

/-- Extrinsic sorting of semantic values mirrors the syntactic typing judgment. -/
inductive Sorted : Cube S → Val M.Carrier → Prop where
  | atom : M.sort a x → Sorted (.atom a) (.atom x)
  | unit : Sorted .unit .unit
  | pair : Sorted I x → Sorted J y → Sorted (.prod I J) (.pair x y)

abbrev Env (n : Nat) := Fin n → Val M.Carrier

def Assigns (Ξ : CubeCtx S n) (ρ : M.Env n) : Prop :=
  ∀ i, M.Sorted (Ξ i) (ρ i)

-- Values for ill-sorted projections are arbitrary. The typing theorem
-- below guarantees that well-typed projections always receive pairs.
def Val.fst {α : Type u} : Val α → Val α
  | .pair x _ => x
  | _ => .unit

def Val.snd {α : Type u} : Val α → Val α
  | .pair _ y => y
  | _ => .unit

def eval (ρ : M.Env n) : Point S n → Val M.Carrier
  | .var i => ρ i
  | .const c => .atom (M.const c)
  | .unit => .unit
  | .pair s t => .pair (eval ρ s) (eval ρ t)
  | .fst t => (eval ρ t).fst
  | .snd t => (eval ρ t).snd

def test (ρ : M.Env n) : Tope S n → Prop
  | .top => True
  | .bot => False
  | .conj p q => test ρ p ∧ test ρ q
  | .disj p q => test ρ p ∨ test ρ q
  | .eq s t => M.eval ρ s = M.eval ρ t
  | .rel r s t =>
    match M.eval ρ s, M.eval ρ t with
    | .atom x, .atom y => M.rel r x y
    | _, _ => False

def Satisfies (ρ : M.Env n) (Φ : TopeCtx S n) : Prop :=
  ∀ p ∈ Φ, M.test ρ p

def pull (ρ : M.Env m) (σ : PSub S n m) : M.Env n :=
  fun i => M.eval ρ (σ i)

theorem eval_subst (ρ : M.Env m) (σ : PSub S n m) (t : Point S n) :
    M.eval ρ (t.subst σ) = M.eval (M.pull ρ σ) t := by
  induction t <;> simp [Point.subst, eval, pull, *]

theorem test_subst (ρ : M.Env m) (σ : PSub S n m) (p : Tope S n) :
    M.test ρ (p.subst σ) ↔ M.test (M.pull ρ σ) p := by
  induction p <;> simp [Tope.subst, test, eval_subst, *]

/-- Each additional rule is checked only in its own declaring context. -/
def Models (T : Theory S) : Prop :=
  ∀ r (ρ : M.Env (T.law r).arity), M.Assigns (T.law r).ctx ρ →
    M.Satisfies ρ (T.law r).premises → M.test ρ (T.law r).conclusion

variable {M : Interpretation S} {Ξ : CubeCtx S n} {ρ : M.Env n}
  {Φ : TopeCtx S n} {p : Tope S n}

theorem Sorted.atom_exists {x : Val M.Carrier} {a : S.Atom}
    (h : M.Sorted (.atom a) x) : ∃ y, x = .atom y ∧ M.sort a y := by
  cases h with
  | atom sorted => exact ⟨_, rfl, sorted⟩

theorem Sorted.projections {x : Val M.Carrier} {I J : Cube S}
    (h : M.Sorted (.prod I J) x) : M.Sorted I x.fst ∧ M.Sorted J x.snd := by
  cases h with
  | pair l r => exact ⟨l, r⟩

theorem Assigns.typed (h : M.Assigns Ξ ρ) {t : Point S n} {I : Cube S}
    (d : Typed Ξ t I) : M.Sorted I (M.eval ρ t) := by
  induction d with
  | var i => exact h i
  | unit => exact .unit
  | const c => exact .atom (M.sorted c)
  | pair _ _ a b => exact .pair a b
  | fst _ ih => exact ih.projections.1
  | snd _ ih => exact ih.projections.2

theorem Assigns.pull (h : M.Assigns Ξ ρ) {Υ : CubeCtx S m} {σ : PSub S m n}
    (d : TypedSub Υ Ξ σ) : M.Assigns Υ (M.pull ρ σ) :=
  fun i => h.typed (d i)

theorem Satisfies.cons (h : M.Satisfies ρ Φ) (hp : M.test ρ p) :
    M.Satisfies ρ (p :: Φ) := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact hp
  · exact h q m

theorem test_inst_congr {s t : Point S n} {q : Tope S (n+1)}
    (e : M.eval ρ s = M.eval ρ t) (a : M.test ρ (q.inst s)) :
    M.test ρ (q.inst t) := by
  have eq : M.pull ρ (PSub.single s) = M.pull ρ (PSub.single t) := by
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ => rfl
  unfold Tope.inst at *
  rw [test_subst, ← eq, ← test_subst]
  exact a

private theorem Sorted.terminal {x : Val M.Carrier} (h : M.Sorted .unit x) :
    x = .unit := by
  cases h
  rfl

private theorem Sorted.eta {x : Val M.Carrier} {I J : Cube S}
    (h : M.Sorted (.prod I J) x) : x = .pair x.fst x.snd := by
  cases h
  rfl

/-- Local soundness. In the rule case, reindex the assignment along
the typed tuple, then apply the declared law to the interpreted premises. -/
theorem Models.sound {T : Theory S} (ok : M.Models T) (d : Deriv T Ξ Φ p)
    (a : M.Assigns Ξ ρ) (h : M.Satisfies ρ Φ) : M.test ρ p := by
  induction d with
  | hyp i _ => exact h _ i.mem
  | truth => exact True.intro
  | absurd _ _ ih => exact False.elim (ih h)
  | conj _ _ ih jh => exact And.intro (ih h) (jh h)
  | left _ ih => exact And.left (ih h)
  | right _ ih => exact And.right (ih h)
  | inl _ _ ih => exact Or.inl (ih h)
  | inr _ _ ih => exact Or.inr (ih h)
  | casesOr _ _ _ ih jh kh =>
    rcases (show _ ∨ _ from ih h) with left | right
    · exact jh (h.cons left)
    · exact kh (h.cons right)
  | refl => exact Eq.refl _
  | symm _ ih => exact Eq.symm (ih h)
  | trans _ _ ih jh => exact Eq.trans (ih h) (jh h)
  | substEq _ _ _ _ _ ih jh => exact test_inst_congr (ih h) (jh h)
  | unit t => exact (a.typed t).terminal
  | betaFst | betaSnd => exact Eq.refl _
  | eta t => exact (a.typed t).eta
  | rule r fit _ ih =>
    apply (M.test_subst _ _ _).mpr
    apply ok r _ (a.pull fit)
    intro q mem
    obtain ⟨i⟩ := Slot.of_mem mem
    exact (M.test_subst _ _ _).mp (ih q i h)

theorem Models.entails {T : Theory S} (ok : M.Models T) (d : Entails T Ξ Φ p)
    (a : M.Assigns Ξ ρ) (h : M.Satisfies ρ Φ) : M.test ρ p := by
  obtain ⟨s⟩ := d
  exact ok.sound s.proof a h

end Interpretation
end RSTT
