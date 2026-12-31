import FlatParameters.HomEdgeBase

/-! Induct on the whole homotopy and specialize to the endpoint paths. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Edge
def checkedBase (n : Nat) := all (U 0) fun i => all (U n) fun t =>
  Induct.baseCase i t (motive n i t)
theorem baseBeta (n : Nat) : Conv (checkedBase n 0) (baseType n 0) := by
  iterate 3 apply Conv.bind (.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta
theorem baseSort0 : Every .empty (checkedBase 0 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem baseSort1 : Every .empty (checkedBase 1 0) (.univ 2) :=
  validate (by unfold accepts; decide +kernel)

def induction (n : Nat) := lam (Induct.inductionType n) fun j =>
  lam (checkedBase n) fun k => lam (U 0) fun i => lam (U n) fun t =>
    four j i t (motive n i t) (two k i t)
def raw (n : Nat) := all (U 0) fun i => all (U n) fun t =>
  all (arr i t) fun f => all (arr i t) fun g =>
    all (Relative.links i f g) (three (motive n i t) f g)
def rule (n : Nat) := all (U 0) fun i => all (U n) fun t =>
  all (arr i t) fun f => all (arr i t) fun g =>
    all (Relative.links i f g) (matchType n i t f g)
def args (n : Nat) := arr (Induct.inductionType n) (arr (checkedBase n) (raw n))
theorem ruleChecked0 : Every .empty (induction 0 0) (args 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem ruleChecked1 : Every .empty (induction 1 0) (args 1 0) :=
  validate (by unfold accepts; decide +kernel)
theorem sort0 : Every .empty (rule 0 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem sort1 : Every .empty (rule 1 0) (.univ 2) :=
  validate (by unfold accepts; decide +kernel)
theorem beta (n : Nat) : Conv (raw n 0) (rule n 0) := by
  iterate 5 apply Conv.bind (.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

def baseOp (n : Nat) := Expr.two .app (base n 0) (shift n Difference.deduceOp)
def ruleOp (n : Nat) := evaluate (induction n 0) (Induct.step n) (baseOp n)
theorem typed (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (ruleOp n) (rule n 0) := by
  have b : Judges Γ (base n 0) (baseArgs n 0) := by
    rcases hn with rfl | rfl
    · exact baseChecked0.closed 0 Γ
    · exact baseChecked1.closed 0 Γ
  have h : Judges Γ (induction n 0) (args n 0) := by
    rcases hn with rfl | rfl
    · exact ruleChecked0.closed 0 Γ
    · exact ruleChecked1.closed 0 Γ
  have s : Judges Γ (rule n 0) (.univ (n+1)) := by
    rcases hn with rfl | rfl
    · exact sort0.closed 0 Γ
    · exact sort1.closed 0 Γ
  have v : Judges Γ (checkedBase n 0) (.univ (n+1)) := by
    rcases hn with rfl | rfl
    · exact baseSort0.closed 0 Γ
    · exact baseSort1.closed 0 Γ
  exact ((h.app (Induct.stepTyped Γ n hn)).app
    ((b.app (Difference.deduceTyped Γ n)).conv v (baseBeta n).symm)).conv s (beta n)

end Edge
end RSTT.FlatParameters.Derivation.HomLocality
