import Foundation.RSTT.Ordinary.Declarations

/-!
# Reflection of base comparison by a free symbol

This argument is syntactic. It does not assume faithfulness of a geometric
realization. In a chain of type equalities starting at a symbol the head slot
cannot change, so all the point comparisons compose at one fixed arity.
-/
namespace RSTT.Ordinary
open Classifying
variable {S : Signature} {T : Language S} {n m : Nat}
  {B : Base T n} {Γ : Ctx S n m}
  {A C E : Ty S n m}

def Follows (B : Base T n) (A C : Ty S n m) : Prop :=
  ∀ {R : Arity S} {i : Nat} {ρ : PSub S R.n n} {σ : TSub S n R.m m},
    T.entries[i]? = some R → A = .symbol i ρ σ →
    ∃ (η : PSub S R.n n) (τ : TSub S n R.m m),
      C = .symbol i η τ ∧ Nonempty (BaseEq (arityBase T R) B ρ η)

theorem Follows.trans (u : Follows B A C) (v : Follows B C E) : Follows B A E := by
  intro R i ρ σ h e
  obtain ⟨η, τ, k, ⟨p⟩⟩ := u h e
  obtain ⟨δ, ν, a, ⟨q⟩⟩ := v h k
  exact ⟨δ,ν,a,⟨p.trans q⟩⟩

theorem Follows.symbol {D : Arity S} {i : Nat} {ρ η : PSub S D.n n}
    {σ τ : TSub S n D.m m} (a : T.entries[i]? = some D)
    (q : BaseEq (arityBase T D) B ρ η) :
    Follows B (.symbol i ρ σ) (.symbol i η τ) := by
  intro R j κ υ b e
  have hi := (Ty.symbol.inj e).2.2.1
  subst j
  rw [a] at b
  cases b
  cases e
  exact ⟨_,_,rfl,⟨q⟩⟩

theorem Follows.refl (a : IsType B Γ A) : Follows B A A :=
  match a with
  | .symbolF e _ p _ => Follows.symbol e (.refl p)
  | .unitF .. | .pathF .. | .piF .. | .sigmaF .. | .extF .. =>
    fun _ eq => nomatch eq

theorem Derivation.follows {A C : Ty S n m} (d : TyEq B Γ A C) : Follows B A C ∧ Follows B C A :=
  match d with
  | .tyRefl a => ⟨Follows.refl a,Follows.refl a⟩
  | .tySym e => e.follows.symm
  | .tyTrans e f => ⟨Follows.trans e.follows.1 f.follows.1, Follows.trans f.follows.2 e.follows.2⟩
  | .symbolEq a _ _ e _ => ⟨Follows.symbol a e, Follows.symbol a e.symm⟩
  | .pathEq .. | .piEq .. | .sigmaEq .. | .extEq .. =>
    by constructor <;> intro _ _ _ _ _ eq <;> contradiction

theorem Derivation.symbol_base {D : Arity S} {i : Nat} {ρ η : PSub S D.n n}
    {σ τ : TSub S n D.m m} (a : T.entries[i]? = some D)
    (d : TyEq B Γ (.symbol i ρ σ) (.symbol i η τ)) :
    Nonempty (BaseEq (arityBase T D) B ρ η) := by
  obtain ⟨_,_,e,q⟩ := d.follows.1 a rfl
  cases e
  exact q

end RSTT.Ordinary
