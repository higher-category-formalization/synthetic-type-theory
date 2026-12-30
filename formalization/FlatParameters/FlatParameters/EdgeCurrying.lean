import FlatParameters.EdgeExchange
import FlatParameters.RhoCurry
import FlatParameters.MatchingPoint

/-! The diagonal restriction has the same invertibility test on
curried sections, retaining the proof coordinate. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Horn (tri ord atPoint thin)
open Matching (iffT)
open Promotion.Rho.Actual (coordsProof coordinatesTyped)
def inCoordinates (i m d : Form) := all i fun y => all i fun u =>
  all (ord m u y) fun p => app d (Horn.atPoint i m y u p)
def inMap (i m d : Form) := lam (rows (tri i m) d) fun f =>
  lam i fun y => lam i fun u => lam (ord m u y) fun p => app f (Horn.atPoint i m y u p)
def curryRule := all (U 0) fun i => all (GluingHorn.op i) fun m => all (arrow (tri i m)) fun d =>
  isEquiv (rows (tri i m) d) (inCoordinates i m d) (inMap i m d)
theorem curryTyped (Γ : Env) : Judges Γ coordsProof (curryRule 0) := coordinatesTyped Γ

def boundDiag (i m : Form) := all i fun u => ord m u u
def alongDiag (i m r d : Form) := lam (inCoordinates i m d) fun t =>
  lam i fun y => three t y y (app r y)
def edgeTest (i m r d : Form) := isEquiv (inCoordinates i m d)
  (rows i (slice i (thin i m r) d)) (alongDiag i m r d)
def frame (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (GluingHorn.op i) fun m => k (boundDiag i m) fun r =>
  k (arrow (tri i m)) (body i m r)
def testRule := frame all fun i m r d =>
  iffT (orth i (tri i m) (thin i m r) d) (edgeTest i m r d)
def testBody := lam Matching.squareType fun sq => lam curryRule fun cur =>
  lam Matching.identicalType fun reflEq =>
  frame lam fun i m r d =>
    let a := rows (tri i m) d
    let b := inCoordinates i m d
    let c := rows i (slice i (thin i m r) d)
    let f := lam a (slice i (thin i m r))
    let g := alongDiag i m r d
    let p := lam a fun s => refl (app f s)
    let k := six sq a b c c (inMap i m d) (lam c id)
    five k f g (three cur i m d) (app reflEq c) p
def testArgs := arr Matching.squareType (arr curryRule (arr Matching.identicalType testRule))
theorem testChecked : Every .empty (testBody 0) (testArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def testOp := Expr.two .app (evaluate (testBody 0) Matching.squareOp coordsProof) Matching.idOp
theorem testTyped (Γ : Env) : Judges Γ testOp (testRule 0) := by
  have h : Judges Γ (testBody 0) (testArgs 0) := testChecked.closed 0 Γ
  exact ((h.app (Matching.squareTyped Γ)).app (curryTyped Γ)).app (Matching.idTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
