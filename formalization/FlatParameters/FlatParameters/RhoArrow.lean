import FlatParameters.RhoInstantiation

/-! Compare the actual total diagram with a pair of displayed edges and a compatible base triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

def carrier (h : Form) := Literal.fixedAt Literal.source Literal.direct h
def marked (h : Form) := Literal.fixedAt target bottom h
def rho (n : Nat) (k h : Form) :=
  let r := Literal.onPaths n Literal.source boundary arrows Literal.through Family.edge Literal.direct k h
  let g := Literal.onPaths n boundary target arrows (toPullback n) bottom Family.edge trivial h
  compose (carrier h) g r
def statement (n : Nat) (k : Form) := all arrows fun h =>
  arr (app Family.isLocal h) (isEquiv (carrier h) (marked h) (rho n k h))
def result (n : Nat) := Expr.subst 0 (Literal.witness n) (statement n (free 5) 6)
def partialProof (n : Nat) :=
  let a := evaluate (evaluate (postProof n) (Literal.source 5) (boundary 5)) (target 5) (arrows 5)
  let b := evaluate (evaluate a (Literal.through 5) (toPullback n 5)) (bottom 5) (Family.edge 5)
  evaluate b (Literal.direct 5) (Literal.witness n)
def action (n : Nat) := evaluate (evaluate (partialProof n) (trivial 5) (Family.isLocal 5))
  (proof n) (Literal.accumulated n)
def theoremType (n : Nat) := hypotheses n (result n)
def derivation (n : Nat) := abstractOver n (action n)

variable (Γ : Env) (n : Nat)
theorem combine (hn : n = 0 ∨ n = 1)
    (u : Judges (stage Γ n) (postProof n) (postType n).read)
    (t : Judges (stage Γ n) (target 5) (.univ n))
    (g : Judges (stage Γ n) (toPullback n 5) (arr boundary target 5))
    (e : Judges (stage Γ n) (bottom 5) (arr target arrows 5))
    (p : Judges (stage Γ n) (Literal.witness n) (Literal.compatibility 5))
    (q : Judges (stage Γ n) (trivial 5) (η n 5))
    (v : Judges (stage Γ n) (proof n) (equivalence n 5))
    (w : Judges (stage Γ n) (Literal.accumulated n) (Literal.test n)) :
    Judges Γ (derivation n) (theoremType n) := by
  have out := Variables.checkAfter (u:=Use.applied 15) (t:=Use.statement n 15) (Use.context n)
    (Use.assignment Γ n hn u t g e p q v w) (by rcases hn with rfl|rfl <;> decide +kernel)
  refine @conclude Γ n (action n) (result n) ?_
  refine Literal.castType out ?_
  rcases hn with rfl|rfl <;> decide +kernel

theorem restrict0 : Judges Γ (derivation 0) (theoremType 0) :=
  combine Γ 0 (.inl rfl) (postReady0 _) (space0 Γ) (map0 Γ) (arrow0 Γ)
    (Literal.compatible0 Γ) (preserves0 Γ) (comparison0 Γ)
    (Literal.applyRestriction Γ 0 (.inl rfl) (Actual.beforeReady0 _) (Literal.compatible0 Γ)
      (Literal.claimTyped0 Γ) (Family.applyRule Γ 0 (Family.rule0 _)))

theorem restrict1 : Judges Γ (derivation 1) (theoremType 1) :=
  combine Γ 1 (.inr rfl) (postReady1 _) (space1 Γ) (map1 Γ) (arrow1 Γ)
    (Literal.compatible1 Γ) (preserves1 Γ) (comparison1 Γ)
    (Literal.applyRestriction Γ 1 (.inr rfl) (Actual.beforeReady1 _) (Literal.compatible1 Γ)
      (Literal.claimTyped1 Γ) (Family.applyRule Γ 1 (Family.rule1 _)))
end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
