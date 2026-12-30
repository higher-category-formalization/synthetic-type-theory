import FlatParameters.RhoSpine

/-! The two endpoints of the path of codes compute to the two fixed-edge restrictions. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Square
open Family (arrows)

def extend (t : Expr) : Nat → Expr
  | 0 => t
  | i+1 => (extend t i).wk 0
def atStage (t : Expr) : Form := fun i => extend t (i-5)

def path (k : Form) := lam horns fun w => app k (app label w)
def recordPath (k : Form) := lam Literal.source fun h => app k (app Literal.direct h)
def incoming (n : Nat) (k m z : Form) :=
  let f := restriction n m
  let g := onFixed n (atStage (Ordinary.over n)) (path k) m
  app g (app f z)
def outgoing (n : Nat) (k m z : Form) :=
  app (Pullback.Standard.rho n (recordPath k) m) z
def prior (n : Nat) (k m z v : Form) :=
  let h := fst z
  let w := boundary h
  let f := triangle h
  let i := reassemble w
  let l := app label w
  let t := app (lam horns fun y => lam (choices y) fun _ => app (path k) y) w
  let op := Action.pack n displayedTotal Family.triangles arrows forget res forgetEdge
    (choices w) i f l t m (snd z)
  app op (transform frame X A h v)
def before (n : Nat) (k m z : Form) :=
  eq (prior n k m z (Joint.fromTotal n)) (prior n k m z (Joint.fromSections n))
def after (n : Nat) (k m z : Form) := eq (incoming n k m z) (outgoing n k m z)
def K := free 7
def changed (n : Nat) (m : Form) :=
  onFixed n (atStage (Ordinary.over n)) (atStage (pathTerm n)) m
def old (n : Nat) (m : Form) :=
  Pullback.Standard.rho n (atStage (Literal.witness n)) m
def commuting (n : Nat) (m z : Form) :=
  eq (app (changed n m) (app (restriction n m) z)) (app (old n m) z)
def square (n : Nat) := all arrows fun m => all (onSource m) (commuting n m)
def rawSquare (n : Nat) := Expr.bind .pi (arrows 5) (.bind .pi (onSource M 6) (relation n))
def triangleLaw (n : Nat) := Expr.bind .lam (arrows 5) (.bind .lam (onSource M 6) (proof n))

def substitute (n : Nat) (x : Expr) := sub (replaceAt 0 (twice (Literal.etaAt n))) x

def leftValue (n : Nat) := prior n K M Z (Joint.fromTotal n) 8
def leftResult (n : Nat) := incoming n K M Z 8
def rightValue (n : Nat) := prior n K M Z (Joint.fromSections n) 8
def rightResult (n : Nat) := outgoing n K M Z 8
theorem compareLeft0 : Conv (leftValue 0) (leftResult 0) :=
  ((Compute.run 230 _ _).get (by decide +kernel)).down

end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
