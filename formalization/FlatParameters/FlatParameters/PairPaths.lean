import FlatParameters.PairCone

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def system (n : Nat) := all (U n) fun b => all (arr b (U n)) fun p =>
  all b fun z => all (app p z) fun r =>
    arr (contr (Form.sum b (app p))) (all b fun w =>
      isEquiv (eq z w) (app p w) (lam (eq z w) (carry n b p z r w)))
def body (n : Nat) := lam (coneType n) fun c => lam (system n) fun k =>
  withPair n lam fun x a i j u v =>
    six k (total x a) (motive x a i u) (put x a i u) (root x a i u)
      (four c x a i u) (put x a j v)
def args (n : Nat) := arr (coneType n) (arr (system n) (statement n))
theorem bodyTyped0 : Every .empty (body 0 0) (args 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem bodyTyped1 : Every .empty (body 1 0) (args 1 0) :=
  validate (by unfold accepts; decide +kernel)



def proof (n : Nat) := evaluate (shift 0 (body n 0)) (cone n) (shift n systemProof.read)
def projection (n : Nat) := shift 0 (projBody n 0)
theorem proofTyped0 (Γ : Env) : Judges Γ (proof 0) (statement 0 0) := by
  have h : Judges Γ (shift 0 (body 0 0)) ((coneType 0 0).fn ((system 0 0).fn (statement 0 0))) :=
    bodyTyped0.closed 0 Γ
  exact (h.applyFn (coneTyped0 Γ)).applyFn (identitySystem Γ 0)
theorem proofTyped1 (Γ : Env) : Judges Γ (proof 1) (statement 1 0) := by
  have h : Judges Γ (shift 0 (body 1 0)) ((coneType 1 0).fn ((system 1 0).fn (statement 1 0))) :=
    bodyTyped1.closed 0 Γ
  exact (h.applyFn (coneTyped1 Γ)).applyFn (identitySystem Γ 1)
theorem projectionTyped0 (Γ : Env) : Judges Γ (projection 0) (projRule 0 0) :=
  projBodyTyped0.closed 0 Γ
theorem projectionTyped1 (Γ : Env) : Judges Γ (projection 1) (projRule 1 0) :=
  projBodyTyped1.closed 0 Γ
end RSTT.FlatParameters.Derivation.PairPaths
