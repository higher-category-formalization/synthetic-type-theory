import FlatParameters.EdgeExpansion
import FlatParameters.MatchingSquare

/-! Restriction to a subshape compares the two evaluations. The
commuting square on dependent sections commutes by conversion. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open RelativeGluing (familyMap)
open Matching (iffT)

def action (b d h : Form) := lam (rows b d) fun z => lam b fun y => two h y (app z y)
def criterion (b d e h : Form) := isEquiv (rows b d) (rows b e) (action b d h)
def compare (b r a j : Form) :=
  all (arrow b) fun d => all (arrow b) fun e => all (familyMap b d e) fun h =>
  arr (app r d) (arr (app r e) (iffT (criterion b d e h)
    (criterion a (slice a j d) (slice a j e) (slice a j h))))
def exchange := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  compare b (ortho a b j) a j
def exchangeBody := lam Matching.squareType fun sq =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
  lam (arrow b) fun d => lam (arrow b) fun e => lam (familyMap b d e) fun h =>
  lam (orth a b j d) fun u => lam (orth a b j e) fun v =>
    let x := rows b d
    let y := rows a (slice a j d)
    let z := rows b e
    let w := rows a (slice a j e)
    let p := lam x (slice a j)
    let q := lam z (slice a j)
    let f := action b d h
    let g := action a (slice a j d) (slice a j h)
    let beta := lam x fun t => refl (app q (app f t))
    five (six sq x y z w p q) f g u v beta

def direct := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (arrow b) fun d => all (arrow b) fun e => all (familyMap b d e) fun h =>
  arr (orth a b j d) (arr (orth a b j e) (iffT (criterion b d e h)
    (criterion a (slice a j d) (slice a j e) (slice a j h))))
theorem exchangeChecked : Every .empty (exchangeBody 0) (arr Matching.squareType direct 0) :=
  validate (by unfold accepts; decide +kernel)
theorem exchangeSort : Every .empty (exchange 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
def exchangeOp := Expr.two .app (exchangeBody 0) Matching.squareOp
theorem exchangeTyped (Γ : Env) : Judges Γ exchangeOp (exchange 0) := by
  have e : Judges Γ (exchangeBody 0) (arr Matching.squareType direct 0) :=
    exchangeChecked.closed 0 Γ
  exact (e.app (Matching.squareTyped Γ)).conv (exchangeSort.closed 0 Γ) (by
    iterate 6 apply Conv.bind (.refl _)
    exact .bind (.symm .beta) (.bind (.symm .beta) (.refl _)))

end RSTT.FlatParameters.Derivation.EdgeComposition
