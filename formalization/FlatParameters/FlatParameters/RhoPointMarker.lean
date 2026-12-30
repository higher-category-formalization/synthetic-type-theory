import FlatParameters.RhoCodeComparison

/-! Insert an arbitrary code over a pair of total edges into the displayed horn. -/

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

def choices (w : Form) := Context.link lo X A w
def baseAt (w c : Form) := basePair I lo X w (fst c)
def point (w c : Form) :=
  pair displayedTotal (baseAt w c) (Context.part I lo X A w c)
def make := lam horns fun w => lam (choices w) (point w)
def makeType := all horns fun w => arr (choices w) displayedTotal
def image (w c : Form) := two make w c
open Context (W P pairContext)
theorem typed (Γ : Env) (n : Nat)
    (j : Judges (stage Γ n) (horns 5) (.univ n))
    (l : Judges (Context.source Γ n) (choices W 6) (.univ n))
    (k : Judges (pairContext Γ n) (atBase 7) (Pullback.Standard.base 7))
    (s : Judges (pairContext Γ n) (Context.part I lo X A W P 7) (disp 7))
    (b : Judges (stage Γ n) (Pullback.Standard.base 5) (.univ n))
    (d : Judges (stage Γ n) (displayed 5) ((Pullback.Standard.base 5).fn (.univ 0))) :
    Judges (stage Γ n) (make 5) (makeType 5) := by
  have a := Display.totalTyped b d
  have p := (a.wk (horns 5)).wk (choices W 6)
  have t := ((d.wkFn (horns 5)).wkFn (choices W 6)).applyFn k
  exact .lam j (.lam l (Judges.pack p k (s.conv t back)))
theorem typed0 (Γ : Env) : Judges (stage Γ 0) (make 5) (makeType 5) :=
  typed Γ 0 (hornsTyped0 Γ) (Context.linkTyped0 Γ)
    (Context.baseTyped0 Γ) (Context.partTyped0 Γ)
    (Pullback.Standard.Variables.baseTyped0 Γ) (Pullback.Standard.Variables.displayTyped0 Γ)
theorem typed1 (Γ : Env) : Judges (stage Γ 1) (make 5) (makeType 5) :=
  typed Γ 1 (hornsTyped1 Γ) (Context.linkTyped1 Γ)
    (Context.baseTyped1 Γ) (Context.partTyped1 Γ)
    (Pullback.Standard.Variables.baseTyped1 Γ) (Pullback.Standard.Variables.displayTyped1 Γ)
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
