import FlatParameters.VerticalContext

/-! The endpoint square commutes as an equality of functions on every initial fiber. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open Transpose (add)
open RelativeGluing (Map Product Glue)
open GlueLift (Preserves)
variable {Γ : Env} {x f g h a c w p : Expr}

def square (x f g h w : Form) :=
  all x fun z =>
  compare lo hi (app f z) (app g z) (app h z) (along I lo GlueLift.unpack x f g h w z)
def squareBody := square (free 0) (free 1) (free 2) (free 3) (free 4) 5
def commuting (x f g h w : Expr) :=
  sub (add (MarkedRows.fourArgs x f g h) w) squareBody

theorem squareEq (x f g h a c w p : Expr) :
    sub (add (add (args x f g h a c) w) p) (Open.conclusion 18) = commuting x f g h w := by
  rfl

theorem vertical (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (ha : Judges Γ a (Display.sections x Realization.segalCode g))
    (hc : Judges Γ c (Categories.pointRezk x g))
    (hw : Judges Γ w (Categories.coherent (Product x) (Glue x f g h)))
    (hp : Judges Γ p (Preserves (Product x) (Glue x f g h)
      (MarkedRows.pulled x g) (MarkedRows.project x f g h))) :
    ∃ r, Judges Γ r (commuting x f g h w) := by
  have e := MarkedRows.fromOpen (σ:=Open.scope) (assign hx hf hg hh ha hc hw hp) Open.complete
  rw [squareEq] at e
  exact ⟨_,e⟩

end RSTT.FlatParameters.Derivation.VerticalTransport
