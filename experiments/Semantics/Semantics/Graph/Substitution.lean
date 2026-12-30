import Semantics.Graph.Relation

/-!
# Reindexing the graph interpretation

All substitution laws below are equalities on raw syntax. In particular
they identify the actual partial equivalence relations of reindexed
types. Lifting under ordinary and point binders acts on different stores.
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

theorem term_ps {n m k : Nat} (ρ : M.Env k) (σ : PSub S n k) (γ : Store M G m) (a : Tm S n m) :
    term ρ γ (a.ps σ) = term (M.pull ρ σ) γ a :=
  match a with
  | .var .. | .unit | .j .. | .abort | .lam .. | .app .. | .pair .. | .fst .. | .snd ..
  | .refl .. | .glue .. | .eval .. | .extLam .. => by
    simp only [Tm.ps, term, eval_subst, test_subst, pull_lift, term_ps]

theorem rel_ps {n m k : Nat} (ρ : M.Env k) (σ : PSub S n k) (γ : Store M G m) (A : Ty S n m) :
    rel ρ γ (A.ps σ) = rel (M.pull ρ σ) γ A :=
  match A with
  | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, rel, term_ps, pull_lift, rel_ps]

theorem good_ps {n m k : Nat} (ρ : M.Env k) (σ : PSub S n k) (γ δ : Store M G m) (A : Ty S n m) :
    Good ρ γ δ (A.ps σ) = Good (M.pull ρ σ) γ δ A :=
  match A with
  | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, Good, rel_ps, term_ps, pull_lift, good_ps]

def pullTerms (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l) : Store M G m :=
  fun i => term ρ γ (σ i)

@[simp] theorem pullTerms_weaken (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l)
    (x : Val M.Carrier) :
    pullTerms (push ρ x) γ (TSub.ps .weaken σ) = pullTerms ρ γ σ :=
  funext fun i => term_ps _ .weaken γ (σ i)

theorem push_comp (γ : Store M G l) (x : Obs M G) (r : Fin m → Fin l) :
    push γ x ∘ up r = push (γ ∘ r) x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem term_ren {n m l : Nat} (ρ : M.Env n) (γ : Store M G l) (r : Fin m → Fin l) (a : Tm S n m) :
    term ρ γ (a.ren r) = term ρ (γ ∘ r) a :=
  match a with
  | .var .. | .unit | .j .. | .abort | .lam .. | .app .. | .pair .. | .fst .. | .snd ..
  | .refl .. | .glue .. | .eval .. | .extLam .. => by
    simp only [Tm.ren, term, Function.comp_apply, term_ren, push_comp]

@[simp] theorem pullTerms_lift (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l)
    (v : Obs M G) :
    pullTerms ρ (push γ v) (TSub.lift σ) = push (pullTerms ρ γ σ) v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact term_ren ρ (push γ v) Fin.succ (σ i)

@[simp] theorem pullTerms_one (ρ : M.Env n) (γ : Store M G m) (a : Tm S n m) :
    pullTerms ρ γ (TSub.one a) = push γ (term ρ γ a) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem term_sub {n m l : Nat} (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l) (a : Tm S n m) :
    term ρ γ (a.sub σ) = term ρ (pullTerms ρ γ σ) a :=
  match a with
  | .var .. | .unit | .j .. | .abort | .lam .. | .app .. | .pair .. | .fst .. | .snd ..
  | .refl .. | .glue .. | .eval .. | .extLam .. => by
    simp only [Tm.sub, term, pullTerms_weaken, pullTerms_lift, term_sub] <;> rfl

theorem rel_sub {n m l : Nat} (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l) (A : Ty S n m) :
    rel ρ γ (A.sub σ) = rel ρ (pullTerms ρ γ σ) A :=
  match A with
  | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, rel, term_sub, pullTerms_lift, pullTerms_weaken, rel_sub]

theorem good_sub {n m l : Nat} (ρ : M.Env n) (γ δ : Store M G l) (σ : TSub S n m l) (A : Ty S n m) :
    Good ρ γ δ (A.sub σ) = Good ρ (pullTerms ρ γ σ) (pullTerms ρ δ σ) A :=
  match A with
  | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, Good, rel_sub, term_sub, pullTerms_lift, pullTerms_weaken, good_sub]

end
end RSTT.Semantics.Graph
