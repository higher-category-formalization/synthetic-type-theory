import FlatParameters.RhoPointwise

/-! Total the displayed restriction. Both the triangle and boundary remember their paths to the chosen first edge. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Family
def restrict (a p q k : Form) := lam (sumSpace a p) fun w =>
  pair (sumSpace a q) (fst w) (two k (fst w) (snd w))
def fixing (a q e h : Form) := lam (sumSpace a q) fun u => eq (app e u) h
def src (a p q k e h : Form) :=
  Form.sum (sumSpace a p) fun z => app (fixing a q e h) (app (restrict a p q k) z)
def tgt (a q e h : Form) := Form.sum (sumSpace a q) (app (fixing a q e h))
def mapOver (a p q k e h : Form) := lam (src a p q k e h) fun z =>
  pair (tgt a q e h) (app (restrict a p q k) (fst z)) (snd z)
def isFixed (a p q k e h : Form) :=
  isEquiv (src a p q k e h) (tgt a q e h) (mapOver a p q k e h)
def criterion (a p q k l e w : Form) :=
  all l fun h => arr (app w h) (isFixed a p q k e h)
def rule (n : Nat) := all (U n) fun a => all (arr a (U 0)) fun p =>
  all (arr a (U 0)) fun q => all (mapping a p q) fun k =>
  all (U n) fun l => all (arr (sumSpace a q) l) fun e => all (arr l (U 0)) fun w =>
  arr (premise a p q k e w) (criterion a p q k l e w)

theorem rule0 (Γ : Env) : Judges Γ (edgeProof 0) (rule 0 0) := edgeReady0 Γ
theorem rule1 (Γ : Env) : Judges Γ (edgeProof 1) (rule 1 0) := edgeReady1 Γ

open Squares (stage)
def result := criterion triangles P Q K arrows edge isLocal
def mounted (n : Nat) :=
  let x := evaluate (evaluate (edgeProof n) (triangles 5) (P 5)) (Q 5) (K 5)
  evaluate (evaluate x (arrows 5) (edge 5)) (isLocal 5) pointwise

theorem applyRule (Γ : Env) (n : Nat) (v : Judges (stage Γ n) (edgeProof n) (rule n 0)) :
    Judges (stage Γ n) (mounted n) (result 5) := by
  have h := ((v.app (Triangular.inputTyped Γ n)).app (pTyped Γ n)).app (qTyped Γ n)
  have k := ((h.app (kTyped Γ n)).app (arrowsTyped Γ n)).app (edgeTyped Γ n)
  exact (k.app (predTyped Γ n)).app (pointwiseTyped Γ n)

end Family
end RSTT.FlatParameters.Derivation.Promotion.Rho
