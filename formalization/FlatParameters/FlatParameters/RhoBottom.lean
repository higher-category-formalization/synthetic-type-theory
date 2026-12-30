import FlatParameters.RhoBoundary

/-! Read the bottom edge of a horn in the total space. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

def sectionOf (h : Form) := Pullback.displayed I lo X A (fst h) (fst (snd h)) (snd (snd h))
def image (w : Form) :=
  lam I fun i => pair whole (app (fst (fst w)) i) (app (fst (snd w)) i)
def forgetEdge := lam displayedTotal image
def bottom := lam target fun z => app forgetEdge (fst (snd z))
def η (n : Nat) := all boundary fun z => eq (app bottom (app (toPullback n) z)) (app Family.edge z)
def trivial := lam boundary fun z => refl (app Family.edge z)
def W := free 5

namespace Variables
def domain := Family.sumSpace (d.baseHorn x) (d.display x a)
def w := free 10
def onHorn := Pullback.displayed i b x a (fst (fst w)) (fst (snd (fst w))) (snd (snd (fst w)))
theorem sectionTyped0 (Γ : Env) :
    Judges ((stage Γ 0).bind (displayedTotal 5)) (sectionOf (fst W) 6) (.univ 0) :=
  checkAfter (u:=onHorn 11) (t:=.univ 0) ((scope 0).bind (domain 10))
    (SubOK.under (μ:=.plain) (b:=domain 10) (assignment Γ 0 (turnReady0.closed 0 _)))
    (by decide +kernel)
theorem sectionTyped1 (Γ : Env) :
    Judges ((stage Γ 1).bind (displayedTotal 5)) (sectionOf (fst W) 6) (.univ 0) :=
  checkAfter (u:=onHorn 11) (t:=.univ 0) ((scope 1).bind (domain 10))
    (SubOK.under (μ:=.plain) (b:=domain 10) (assignment Γ 1 (turnReady1.closed 0 _)))
    (by decide +kernel)
end Variables
variable (Γ : Env) (n : Nat)
theorem forgetEdgeTyped (b : Judges (stage Γ n) (base 5) (.univ n))
    (d : Judges (stage Γ n) (displayed 5) (arr base (U 0) 5))
    (s : Judges ((stage Γ n).bind (displayedTotal 5)) (sectionOf (fst W) 6) (.univ 0)) :
    Judges (stage Γ n) (forgetEdge 5) (arr displayedTotal arrows 5) := by
  let Δ := (stage Γ n).bind (displayedTotal 5)
  have w : Judges Δ (W 6) (displayedTotal 6) := .here
  have u := w.fst.fst
  have v := (w.snd.conv s .beta).fst
  have e := (u.wk (I 0)).app Judges.here
  have z := (v.wk (I 0)).app Judges.here
  have y := Display.totalTyped b (show Judges (stage Γ n) (displayed 5)
    ((base 5).fn (.univ 0)) from d)
  have j := ((Family.totalTyped Γ n).wk (displayedTotal 5)).wk (I 0)
  exact .lam y (.lam (.basic .interval) (.pack j e z))

theorem bottomTyped (t : Judges (stage Γ n) (target 5) (.univ n))
    (p : Judges (stage Γ n) (forgetEdge 5) (arr displayedTotal arrows 5)) :
    Judges (stage Γ n) (bottom 5) (arr target arrows 5) := by
  have z : Judges ((stage Γ n).bind (target 5)) (W 6) (target 6) := .here
  exact .lam t ((p.wk (target 5)).app z.snd.fst)

end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
