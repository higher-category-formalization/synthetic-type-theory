import FlatParameters.RhoLiteral

/-! Compare the evaluated edge of the dependent restriction with H ∘ edge01 by the Σ-η path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Literal
open Squares (A X stage)
open Family (whole arrows boundary)

def etaAt (n : Nat) := evaluate (Expr.two .app (Actual.toLeft n) (.basic .interval)) (X 5) (A 5)
def baseDiagram := arr I X
def extra := Form.sum baseDiagram fun f => all I fun i => app A (app f i)
def down := lam arrows fun h =>
  pair extra (lam I fun i => fst (app h i)) (lam I fun i => snd (app h i))
def up := lam extra fun w => lam I fun i => pair whole (app (fst w) i) (app (snd w) i)
def identityLaw := all arrows fun h => eq (app up (app down h)) h
def atSource := app direct H
def left := app Family.edge (app through H)
def compatibility := all source fun h => eq (app Family.edge (app through h)) (app direct h)
def witness (n : Nat) := Expr.bind .lam (source 5)
  (.two .app ((etaAt n).wk 0) (atSource 6))

theorem firstBeta : Conv (app up (app down atSource) 6) (left 6) :=
  ((conversion _ _ 95).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem throughTyped : Judges (stage Γ n) (through 5) (arr source boundary 5) := by
  have z := ((projectTyped Γ n).wk (source 5)).app (hTyped Γ n)
  exact .lam (sourceTyped Γ n) (((restrictTyped Γ n).wk (source 5)).app z)
theorem compatible (h : Judges (stage Γ n) (etaAt n) (identityLaw 5)) :
    Judges (stage Γ n) (witness n) (compatibility 5) := by
  have x := ((directTyped Γ n).wk (source 5)).app (hTyped Γ n)
  have y := ((Family.edgeTyped Γ n).wk (source 5)).app
    (((throughTyped Γ n).wk (source 5)).app (hTyped Γ n))
  have e := Judges.ident ((Family.arrowsTyped Γ n).wk (source 5)) y x
  have q := (h.wk (source 5)).app x
  exact .lam (sourceTyped Γ n) (q.conv e (.two firstBeta (.refl _)))
theorem compatible0 : Judges (stage Γ 0) (witness 0) (compatibility 5) :=
  compatible Γ 0 ((((Actual.leftReady0 (stage Γ 0)).app (.basic .interval)).app
    (Family.xTyped Γ 0)).app (Family.aTyped Γ 0))
theorem compatible1 : Judges (stage Γ 1) (witness 1) (compatibility 5) :=
  compatible Γ 1 ((((Actual.leftReady1 (stage Γ 1)).app (.basic .interval)).app
    (Family.xTyped Γ 1)).app (Family.aTyped Γ 1))
end Literal
end RSTT.FlatParameters.Derivation.Promotion.Rho
