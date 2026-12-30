import FlatParameters.EdgeTwoFaces

/-! Combine the inner extension over the two short edges with the
two-section result. Only the marked diagonal restriction remains. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Matching (iffT)
open Promotion.DiagramTest (P pTyped)
open Inner (D s T context premise premiseSorted rightTest rightSorted literal)

def diagonalAt (d t : Form) := orth I T TT.diagonal (lam T fun z =>
  mark (eq (fst (snd z)) lo) (app d z) (app t z))
def corner := diagonalAt D s
def conclusion (d t : Form) := iffT (onEdge I TT.edge12 P d t) (onEdge I TT.diagonal P d t)
def target := conclusion D s
def need := tests I uses T TT.edge12 height D s
def needDiag := tests I uses T TT.diagonal height D s
def baseData := [rows T D 1, arrow T 0]
theorem legal (Γ : Env) : Extends (context Γ) baseData :=
  Extends.bind (Extends.empty.bind _) _
theorem dVar (Γ : Env) : Judges (context Γ) (D 2) (arrow T 2) :=
  (Judges.here (Γ:=Γ) (a:=arrow T 0)).wk (rows T D 1)
theorem tVar (Γ : Env) : Judges (context Γ) (s 2) (rows T D 2) := .here
theorem markedVar (Γ : Env) : Judges (context Γ) (literal 2) (arrow T 2) :=
  ofOld (g:=baseData) (TT.checked 140 (by decide +kernel)) (legal Γ)
theorem cornerSort (Γ : Env) : Judges (context Γ) (corner 2) (.univ 0) := by
  have b : Judges (context Γ) (rows I (slice I TT.diagonal literal) 2) (.univ 0) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have l : Judges (context Γ) (lam Inner.testSource (slice I TT.diagonal) 2)
      (arr Inner.testSource (all I fun x => app literal (app TT.diagonal x)) 2) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  exact invertibleTyped (Inner.tsxTyped Γ) b
    (l.conv ((Inner.tsxTyped Γ).fn b) (.bind (.refl _) (.bind (.refl _) (.symm .beta))))

theorem predicate0 (Γ : Env) : Judges (context Γ) (onEdge I TT.edge12 P D s 2) (.univ 0) := by
  have a : Judges (context Γ) (slice I TT.edge12 D 2) (arrow I 2) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have b : Judges (context Γ) (slice I TT.edge12 s 2) (all I (fun x => app D (app TT.edge12 x)) 2) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have c : Judges (context Γ) (rows I (slice I TT.edge12 D) 2) (.univ 0) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have d : Judges (context Γ) (slice I TT.edge12 s 2) (rows I (slice I TT.edge12 D) 2) :=
    b.conv c (.bind (.refl _) (.symm .beta))
  exact ((pTyped (context Γ)).app a).app d
theorem predicate1 (Γ : Env) : Judges (context Γ) (onEdge I TT.diagonal P D s 2) (.univ 0) := by
  have a : Judges (context Γ) (slice I TT.diagonal D 2) (arrow I 2) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have b : Judges (context Γ) (slice I TT.diagonal s 2) (all I (fun x => app D (app TT.diagonal x)) 2) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have c : Judges (context Γ) (rows I (slice I TT.diagonal D) 2) (.univ 0) :=
    ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
  have d : Judges (context Γ) (slice I TT.diagonal s 2) (rows I (slice I TT.diagonal D) 2) :=
    b.conv c (.bind (.refl _) (.symm .beta))
  exact ((pTyped (context Γ)).app a).app d
theorem targetSort (Γ : Env) : Judges (context Γ) (target 2) (.univ 0) := by
  have a := predicate0 Γ
  have b := predicate1 Γ
  exact Products.pairTyped (a.fn b) (b.fn a)
theorem needBeta : Conv (need 2) (rightTest 2) :=
  ((conversion _ _ 80).get (by decide +kernel)).down
theorem needDiagBeta : Conv (needDiag 2) (corner 2) :=
  ((conversion _ _ 80).get (by decide +kernel)).down
def applied := evaluate facesOp (D 2) (s 2)
def second := (corner 2).fn (target 2)
theorem appliedTyped (Γ : Env) : Judges (context Γ) applied ((rightTest 2).fn second) := by
  have h : Judges (context Γ) applied ((need 2).fn ((needDiag 2).fn (target 2))) :=
    ((facesTyped (context Γ)).app (dVar Γ)).app (tVar Γ)
  exact h.conv ((rightSorted Γ).fn ((cornerSort Γ).fn (targetSort Γ)))
    (.bind needBeta (convWk (.bind needDiagBeta (.refl _))))
def both := Matching.opp (premise 2) (evaluate rightOp (D 2) (s 2)) applied
theorem bothTyped (Γ : Env) : Judges (context Γ) both ((premise 2).fn second) :=
  Matching.oppTyped (b:=rightTest 2) (premiseSorted Γ) (((rightTyped (context Γ)).app (dVar Γ)).app (tVar Γ))
    (appliedTyped Γ)
def criteria := all (arrow T) fun d => all (rows T d) fun t =>
  arr (orth TT.horn T TT.incl d) (arr (diagonalAt d t) (conclusion d t))
def criteriaOp := Expr.bind .lam (arrow T 0) (.bind .lam (rows T D 1) both)
theorem criteriaTyped (Γ : Env) : Judges Γ criteriaOp (criteria 0) := by
  have a : Judges (Γ.bind (arrow T 0)) (rows T D 1) (.univ 0) :=
    .pi (Triangle.shapeTyped _) (Display.evalTyped (Judges.here (a:=arrow T 0)))
  exact .lam ((Triangle.shapeTyped Γ).fn (.typeU 0)) (.lam a (bothTyped Γ))

end RSTT.FlatParameters.Derivation.EdgeComposition
