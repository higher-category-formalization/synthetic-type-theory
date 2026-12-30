import FlatParameters.RhoPostcompose

/-! A simultaneous substitution for the composite over the fixed total arrow. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

namespace Use
open Transpose (add)
def op := free 0
def a := free 1
def b := free 2
def c := free 3
def l := free 4
def r := free 5
def g := free 6
def e := free 7
def d := free 8
def i := free 9
def p := free 10
def q := free 11
def w := free 12
def h := free 13
def v := free 14
def commute (x f z y : Form) := all x fun u => eq (app z (app f u)) (app y u)
def statement (n : Nat) := all l fun t => arr (app w t)
  (isEquiv (Literal.fixedAt a i t) (Literal.fixedAt c e t)
    (compose (Literal.fixedAt a i t)
      (Literal.onPaths n b c l g e d q t) (Literal.onPaths n a b l r d i p t)))
def applied := four (four (six op a b c l r g) e d i p) q w h v
def context (n : Nat) := ([
  Literal.relative n a b l r d i p w 14, isEquiv b c g 13, arr l (U 0) 12,
  commute b g e d 11, commute a r d i 10, arr a l 9, arr b l 8, arr c l 7,
  arr b c 6, arr a b 5, U n 4, U n 3, U n 2, U n 1, (postType n).read] :
  List Expr).foldr (fun y s => Scope.bind s y) Scope.empty
def instanceAt (n : Nat) :=
  let t := add (add (add (fun _ => .univ 0) (postProof n)) (Literal.source 5)) (boundary 5)
  let f := add (add (add t (target 5)) (arrows 5)) (Literal.through 5)
  let u := add (add (add f (toPullback n 5)) (bottom 5)) (Family.edge 5)
  let z := add (add (add u (Literal.direct 5)) (Literal.witness n)) (trivial 5)
  add (add (add z (Family.isLocal 5)) (proof n)) (Literal.accumulated n)

theorem assignment (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
    (u : Judges (stage Γ n) (postProof n) (postType n).read)
    (t : Judges (stage Γ n) (target 5) (.univ n))
    (g : Judges (stage Γ n) (toPullback n 5) (arr boundary target 5))
    (e : Judges (stage Γ n) (bottom 5) (arr target arrows 5))
    (p : Judges (stage Γ n) (Literal.witness n) (Literal.compatibility 5))
    (q : Judges (stage Γ n) (trivial 5) (η n 5))
    (v : Judges (stage Γ n) (proof n) (equivalence n 5))
    (w : Judges (stage Γ n) (Literal.accumulated n) (Literal.test n)) :
    SubOK (context n).env (stage Γ n) (instanceAt n) := by
  unfold context instanceAt
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType w ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact v)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.predTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact q)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact p)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Literal.directTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.edgeTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact e)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact g)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Literal.throughTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.arrowsTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact t)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.boundaryTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Literal.sourceTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact u)
  intro k t ρ w
  cases w.1
end Use

end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
