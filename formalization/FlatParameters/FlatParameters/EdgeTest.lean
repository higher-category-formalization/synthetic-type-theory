import FlatParameters.EdgeDependent
import FlatParameters.EdgeUnsort

/-! Specialize the total-space test to the two implications for local edges. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

set_option pp.maxSteps 900
open Promotion.DiagramTest (P)
open Inner (D s T context)
namespace Total
def row := lam T fst
def need := onEdge I TT.edge01 P D s
def given (d t : Form) := arr (onEdge I TT.edge01 P d t) (conclusion d t)
def marks := lam (arrow T) fun d => lam (rows T d) (given d)
theorem lowerTyped (Γ : Env) : Judges (context Γ) (need 2) (.univ 0) := by
  have a : Judges (context Γ) (slice I TT.edge01 D 2) (arrow I 2) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have b : Judges (context Γ) (slice I TT.edge01 s 2) (all I (fun x => app D (app TT.edge01 x)) 2) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have c : Judges (context Γ) (rows I (slice I TT.edge01 D) 2) (.univ 0) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have d : Judges (context Γ) (slice I TT.edge01 s 2) (rows I (slice I TT.edge01 D) 2) :=
    b.conv c (.bind (.refl _) (.symm .beta))
  exact ((Promotion.DiagramTest.pTyped (context Γ)).app a).app d
theorem marksTyped (Γ : Env) : Judges Γ (marks 0) (test T 0) := by
  have a : Judges (Γ.bind (arrow T 0)) (rows T D 1) (.univ 0) :=
    .pi (Triangle.shapeTyped _) (Display.evalTyped (Judges.here (a:=arrow T 0)))
  exact .lam ((Triangle.shapeTyped Γ).fn (.typeU 0))
    (.lam a ((lowerTyped Γ).fn (targetSort Γ)))
def trimmed (n : Nat) := unsorted n I T row height
theorem trimmed0 (Γ : Env) : Judges Γ (unsort 0) (trimmed 0 0) := by
  have s : Judges Γ (trimmed 0 0) (.univ 1) := closed (TT.checked 130 (by decide +kernel)) Γ
  exact (unsortTyped0 Γ).conv s ((conversion _ _ 50).get (by decide +kernel)).down
theorem trimmed1 (Γ : Env) : Judges Γ (unsort 1) (trimmed 1 0) := by
  have s : Judges Γ (trimmed 1 0) (.univ 2) := closed (TT.checked 130 (by decide +kernel)) Γ
  exact (unsortTyped1 Γ).conv s ((conversion _ _ 50).get (by decide +kernel)).down
def step (n : Nat) := evaluate (evaluate (evaluate (restore n 0) (I 0) (T 0))
  (row 0) (height 0)) (unsort n) (marks 0)
def stepRule (n : Nat) := all (U n) fun x => all (arrow x) fun a =>
  arr (overSquares I T row height marks x a) (overTriangles T marks x a)
theorem stepTyped {n : Nat} (h : Every .empty (restore n 0) (restoring n 0))
    (u : ∀ Γ, Judges Γ (unsort n) (trimmed n 0))
    (Γ : Env) : Judges Γ (step n) (stepRule n 0) := by
  have r : Judges Γ (row 0) (arr T I 0) := .lam (Triangle.shapeTyped Γ) Judges.here.fst
  have he := h.closed 0 Γ
  rw [RelativeGluing.unshift, RelativeGluing.unshift] at he
  have a := (he.app (.basic .interval)).app (Triangle.shapeTyped Γ)
  have b : Judges Γ (evaluate (evaluate (restore n 0) (I 0) (T 0)) (row 0) (height 0))
      (restoreType n I T row height 0) := (a.app r).app (heightTyped Γ)
  exact (b.app (u Γ)).app (marksTyped Γ)
end Total

end RSTT.FlatParameters.Derivation.EdgeComposition
