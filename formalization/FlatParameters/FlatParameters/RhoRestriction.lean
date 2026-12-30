import FlatParameters.RhoTotal

/-! A restriction equivalence for dependent triangles and boundaries, over the specified arrow of the total space. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

open Squares (stage parameter completeness innerness choices)
def hypotheses (n : Nat) (q : Expr) := Expr.bind .pi (.univ n)
  (.bind .pi parameter (.bind .pi completeness (.bind .pi innerness
    (.bind .pi choices q))))
def abstractOver (n : Nat) (p : Expr) := Expr.bind .lam (.univ n)
  (.bind .lam parameter (.bind .lam completeness (.bind .lam innerness
    (.bind .lam choices p))))

theorem conclude {Γ : Env} {n : Nat} {p q : Expr} (h : Judges (stage Γ n) p q) :
    Judges Γ (abstractOver n p) (hypotheses n q) :=
  .lam (.typeU n) (.lam (Judges.fn Judges.here (.typeU 0))
    (.lam (Squares.completenessTyped Γ n) (.lam (Squares.innernessTyped Γ n)
      (.lam (Squares.choicesTyped Γ n) h))))

def totalTest (n : Nat) := hypotheses n (Family.result 5)
def totalFixed (n : Nat) := abstractOver n (Family.mounted n)

theorem smallBase (Γ : Env) : Judges Γ (totalFixed 0) (totalTest 0) :=
  conclude (Family.applyRule Γ 0 (Family.rule0 _))

theorem largeBase (Γ : Env) : Judges Γ (totalFixed 1) (totalTest 1) :=
  conclude (Family.applyRule Γ 1 (Family.rule1 _))

end RSTT.FlatParameters.Derivation.Promotion.Rho
