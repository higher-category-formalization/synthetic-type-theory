import FlatParameters.RhoEta

/-! Restriction from the literal function space of Δ²-diagrams into the total family. The source edge is H ∘ edge01. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Literal
open Squares (A X stage)
open Family (whole arrows boundary)

def fixedAt (x e h : Form) := Form.sum x (app (lam x fun z => eq (app e z) h))
def motion (n : Nat) (l x y p t : Form) :=
  four (binary (.ind n) l x) (lam l fun z => lam (eq x z) fun _ => arr (eq z t) (eq x t))
    (lam (eq x t) id) y p
def onPaths (n : Nat) (a c l r e d k t : Form) := lam (fixedAt a d t) fun z =>
  pair (fixedAt c e t) (app r (fst z))
    (app (motion n l (app e (app r (fst z))) (app d (fst z)) (app k (fst z)) t) (snd z))
def relative (n : Nat) (a c l r e d k w : Form) := all l fun t =>
  arr (app w t) (isEquiv (fixedAt a d t) (fixedAt c e t) (onPaths n a c l r e d k t))

def over (n : Nat) (k : Form) :=
  relative n source boundary arrows through Family.edge direct k Family.isLocal
def test (n : Nat) := Expr.subst 0 (witness n) (over n (free 5) 6)
def initial (n : Nat) :=
  let a := evaluate (evaluate (Actual.before n) (source 5) (partials 5))
    (boundary 5) (arrows 5)
  evaluate (evaluate a (project 5) (restriction 5)) (Family.edge 5) (direct 5)
def accumulated (n : Nat) :=
  evaluate (evaluate (initial n) (witness n) (Family.isLocal 5)) (term n) (Family.mounted n)
def derivation (n : Nat) := abstractOver n (accumulated n)
def theoremType (n : Nat) := hypotheses n (test n)

def endpoint (n : Nat) :=
  all compatibility fun k => all (arr arrows (U 0)) fun w =>
    arr claim
      (arr (Family.criterion Family.triangles Family.P Family.Q Family.K arrows Family.edge w)
      (relative n source boundary arrows through Family.edge direct k w))

variable (Γ : Env) (n : Nat)
theorem castType {Δ : Env} {t a b : Expr} (v : Judges Δ t a) (e : a = b) :
    Judges Δ t b := e ▸ v

theorem untilPath (hn : n = 0 ∨ n = 1)
    (rule : Judges (stage Γ n) (Actual.before n) (Actual.beforeType n).read) :
    Judges (stage Γ n) (initial n) (endpoint n 5) := by
  have p := ((rule.app (sourceTyped Γ n)).app (partialsTyped Γ n))
  have q := (p.app (Family.boundaryTyped Γ n)).app (Family.arrowsTyped Γ n)
  have r := (q.app (projectTyped Γ n)).app (restrictTyped Γ n)
  refine castType ((r.app (Family.edgeTyped Γ n)).app (directTyped Γ n)) ?_
  rcases hn with rfl|rfl <;> decide +kernel

theorem applyRestriction (hn : n = 0 ∨ n = 1)
    (rule : Judges (stage Γ n) (Actual.before n) (Actual.beforeType n).read)
    (k : Judges (stage Γ n) (witness n) (compatibility 5))
    (u : Judges (stage Γ n) (term n) (claim 5))
    (v : Judges (stage Γ n) (Family.mounted n) (Family.result 5)) :
    Judges (stage Γ n) (accumulated n) (test n) := by
  have h := ((untilPath Γ n hn rule).app k).app (Family.predTyped Γ n)
  have w : Judges (stage Γ n) (evaluate (initial n) (witness n) (Family.isLocal 5))
      ((claim 5).fn ((Family.result 5).fn (test n))) := by
    refine castType h ?_
    rcases hn with rfl|rfl <;> decide +kernel
  exact (w.applyFn u).applyFn v

theorem restrict0 : Judges Γ (derivation 0) (theoremType 0) :=
  conclude (applyRestriction Γ 0 (.inl rfl) (Actual.beforeReady0 _) (compatible0 Γ)
    (claimTyped0 Γ) (Family.applyRule Γ 0 (Family.rule0 _)))

theorem restrict1 : Judges Γ (derivation 1) (theoremType 1) :=
  conclude (applyRestriction Γ 1 (.inr rfl) (Actual.beforeReady1 _) (compatible1 Γ)
    (claimTyped1 Γ) (Family.applyRule Γ 1 (Family.rule1 _)))
end Literal
end RSTT.FlatParameters.Derivation.Promotion.Rho
