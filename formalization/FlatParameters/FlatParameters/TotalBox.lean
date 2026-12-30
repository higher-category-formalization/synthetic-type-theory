import FlatParameters.TotalPush

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def nullOp (n : Nat) := evaluate (nullProof n).read
  (if n = 0 then shift 0 extProof.read else GlobalChoice.enlarge) (qinvRule n).read
def stable (a : Expr) := Expr.bind .lam a (.bind .lam (.basic .interval) (.var 1))
def extract (a : Expr) := Expr.bind .lam (.one .flat a) (.one .out (.var 0))

def Detects (n : Nat) :=
  ∀ {Γ : Env} {a t : Expr}, Judges (Γ.lock .flat) a (.univ n) →
    Judges Γ t (invertible a a.power (stable a)) →
      ∃ u, Judges Γ u (invertible (.one .flat a) a (extract a))

theorem nullOpTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (nullOp n) (nullType n).read := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · exact ((nullProofChecked0.closed 0 Γ).app (functionExtensionality Γ 0)).app (qinv Γ 0)
  · exact ((nullProofChecked1.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)).app (qinv Γ 1)

theorem isNull {Γ : Env} {a c : Expr} {n : Nat} (hn : n ≤ 1)
    (ha : Judges Γ a (.univ n)) (hc : Judges Γ c (contraction a)) :
    Judges Γ (.two .app (evaluate (nullOp n) (.basic .interval) a) c)
      (invertible a a.power (stable a)) := by
  have t := ((nullOpTyped Γ n hn).app (.basic .interval)).app ha
  change Judges Γ _ (Expr.subst 0 a
    ((contraction (.var 0)).fn (invertible (.var 0) (Expr.var 0).power (stable (.var 0))))) at t
  rw [← sub_replace,sub_fn,sub_invertible,sub_contraction,Expr.power,sub_fn] at t
  exact t.applyFn hc

theorem flatContract {Γ : Env} {a c : Expr} {n : Nat} (hn : n ≤ 1) (detect : Detects n)
    (ha : Judges (Γ.lock .flat) a (.univ n)) (hc : Judges Γ c (contraction a)) :
    ∃ u, Judges Γ u (contraction (.one .flat a)) := by
  obtain ⟨_,p⟩ := detect ha (isNull hn ha.fromLock hc)
  have t : Judges Γ (extract a) ((Expr.one .flat a).fn a) :=
    .lam (.flat ha) (.out .here)
  have k := Equiv.symmTyped (.flat ha) ha.fromLock (packEquiv (.flat ha) ha.fromLock t p)
  exact ⟨_,moveTyped ha.fromLock (.flat ha) k.fst (equivProof k) hc⟩

end TotalContraction
end RSTT.FlatParameters.Derivation
