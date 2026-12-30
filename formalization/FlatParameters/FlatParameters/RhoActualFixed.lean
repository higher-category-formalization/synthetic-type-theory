import FlatParameters.RhoActualMap

/-! Fix a total edge using the entire fiber of the first face map. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

open Family (arrows)
def byEdge (m : Form) := Literal.fixedAt space front m
def onSource (m : Form) := Pullback.Standard.carrier m
def retained (n : Nat) := all Literal.source fun h =>
  eq (app front (app (rho n) h)) (app Literal.direct h)
def firstPath := lam Literal.source fun h => refl (app Literal.direct h)
def restriction (n : Nat) (m : Form) :=
  Literal.onPaths n Literal.source space arrows (rho n) front Literal.direct firstPath m
def leading (n : Nat) := app front (app (rho n) H)
theorem computes (n : Nat) : Conv (leading n 6) (app Literal.direct H 6) := by
  apply Conv.trans .beta
  apply Conv.trans (.two (.refl _) (.one (.one .beta)))
  apply Conv.trans (.two (.refl _) (.trans (.one .snd) .fst))
  apply Conv.trans .beta
  apply Conv.trans .fst
  exact ((conversion _ _ 95).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem frontTyped
    (s : Judges (stage Γ n) (space 5) (.univ n))
    (h : Judges (stage Γ n) (horns 5) (.univ n)) :
    Judges (stage Γ n) (front 5) (arr space arrows 5) := by
  have w : Judges ((stage Γ n).bind (space 5)) (H 6) (space 6) := .here
  exact .lam s (((labelTyped Γ n h).wk (space 5)).app w.snd.fst)
theorem retainedTyped
    (s : Judges (stage Γ n) (space 5) (.univ n))
    (h : Judges (stage Γ n) (horns 5) (.univ n))
    (r : Judges (stage Γ n) (rho n 5) (arr Literal.source space 5)) :
    Judges (stage Γ n) (firstPath 5) (retained n 5) := by
  let t := Literal.source 5
  have f := ((frontTyped Γ n s h).wk t).app ((r.wk t).app (Literal.hTyped Γ n))
  have d := ((Literal.directTyped Γ n).wk t).app (Literal.hTyped Γ n)
  have e := Judges.ident ((Family.arrowsTyped Γ n).wk t) f d
  exact .lam (Literal.sourceTyped Γ n) ((Judges.refl d).conv e (.two (computes n).symm (.refl _)))
theorem retainedTyped0 : Judges (stage Γ 0) (firstPath 5) (retained 0 5) :=
  retainedTyped Γ 0 (spaceTyped0 Γ) (hornsTyped0 Γ) (rhoTyped0 Γ)
theorem retainedTyped1 : Judges (stage Γ 1) (firstPath 5) (retained 1 5) :=
  retainedTyped Γ 1 (spaceTyped1 Γ) (hornsTyped1 Γ) (rhoTyped1 Γ)
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
