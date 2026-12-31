import FlatParameters.Preserved38Fiber
import FlatParameters.HomEndpoints
import FlatParameters.IteratedGlueLines

/-! Instantiate the marking predicate and the two pointwise tests,
keeping the large base, the decoder and its action open. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
open HomEndpoints (separate sub_separate)
open GlueLift (Preserves)
open Promotion.DiagramTest (P)

def I := Expr.basic .interval
def lo := Expr.basic .lo
def hi := Expr.basic .hi
def side (q j : Expr) := Expr.bind .lam I (.two .app (.one .fst (Display.eval q)) (j.wk 0))
def source (q : Expr) := side q lo
def target (q : Expr) := side q hi
def line (q m : Expr) := Expr.bind .lam I (.two .app (m.wk 0) (.one .fst (Display.eval q)))
def keeps (d m q : Expr) := Preserves I (after I d (source q)) (after I d (target q)) (line q m)

def image (t d m a b : Expr) :=
  evaluate (evaluate (evaluate (evaluate (Fiber38.rawMap 0) I lo) hi t) d m) a b
def result (t d m a b q : Expr) :=
  let f := image t d m a b
  Expr.two .ident (.two .app f (.two .app q lo)) (.two .app f (.two .app q hi))
def claim (t d m a b q : Expr) := (keeps d m q).fn (result t d m a b q)
def curve (t d m a b : Expr) := Expr.bind .pi (separate t a b).power
  (claim (t.wk 0) (d.wk 0) (m.wk 0) (a.wk 0) (b.wk 0) (.var 0))
def last (t d m a : Expr) := Expr.bind .pi t
  (curve (t.wk 0) (d.wk 0) (m.wk 0) (a.wk 0) (.var 0))
def both (t d m : Expr) := Expr.bind .pi t (last (t.wk 0) (d.wk 0) (m.wk 0) (.var 0))
def acts (t d : Expr) := Expr.bind .pi t.power
  ((Expr.two .app (d.wk 0) (.two .app (.var 0) lo)).fn
    (.two .app (d.wk 0) (.two .app (.var 0) hi)))
def action (t d : Expr) := Expr.bind .pi (acts t d) (both (t.wk 0) (d.wk 0) (.var 0))
def premise (t d : Expr) := (Display.sections t Realization.segalCode d).fn
  ((Categories.pointRezk t d).fn ((Categories.coherent t d).fn (action t d)))
def decoder (t : Expr) := Expr.bind .pi (t.fn (.univ 0)) (premise (t.wk 0) (.var 0))

def intervalOp := Expr.two .app
  (evaluate (evaluate (evaluate (evaluate Fiber.op I lo) hi (P 0))
    Realization.segalCode Categories.rezk) Categories.lifts Stationary.result) (GlueLift.unpack 0)

theorem intervalTyped (Γ : Env) :
    Judges Γ intervalOp (.bind .pi (.univ 1) (decoder (.var 0))) := by
  have a := (((Fiber.typed Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have b := (a.app (Promotion.DiagramTest.pTyped Γ)).app (Realization.codeTyped Γ)
  have c := (b.app (Categories.rezkTyped Γ)).app (Categories.liftsTyped Γ)
  exact (c.app (VerticalTransport.stableTyped Γ)).app (GlueLift.decodeTyped Γ)

end RSTT.FlatParameters.Derivation.Preserved38
