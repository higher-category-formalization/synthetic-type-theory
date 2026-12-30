import FlatParameters.RhoPrecompose

/-! Read the two projections on the actual interval simplex and the first edge by literal precomposition. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Literal
open Squares (A X stage)
open Family (whole arrows P Q K boundary sumSpace)
def source := arr TT.simplex whole
def partials := sumSpace Family.triangles P
def project := lam source fun h =>
  pair partials (lam TT.simplex fun z => fst (app h z))
    (lam I fun i => lam I fun j => lam (le j i) fun r => snd (app h (TT.triangleAt i j r)))
def restriction := Family.restrict Family.triangles P Q K
def direct := lam source fun h => compose I h TT.edge01
def through := compose source restriction project
def claim := isEquiv source partials project
def term (n : Nat) := evaluate (evaluate (Actual.splitting n) (.basic .interval)
  (.basic .meet)) (X 5) (A 5)

variable (Γ : Env) (n : Nat)
theorem sourceTyped : Judges (stage Γ n) (source 5) (.univ n) :=
  Judges.fn (Triangle.shapeTyped _) (Family.totalTyped Γ n)
theorem partialsTyped : Judges (stage Γ n) (partials 5) (.univ n) := by
  have t := Display.totalTyped (Triangular.inputTyped Γ n) (Family.pTyped Γ n)
  rw [Nat.max_zero] at t
  exact t

theorem directTyped : Judges (stage Γ n) (direct 5) (arr source arrows 5) := by
  let Δ := (stage Γ n).bind (source 5)
  have e : Judges (Δ.bind (I 0)) (TT.edge01 0) ((I 0).fn Triangle.shape) :=
    .lam (.basic .interval) (Family.edgePoint _)
  have h : Judges Δ (.var 0) (Triangle.shape.fn (whole 6)) := .here
  exact .lam (sourceTyped Γ n) (.lam (.basic .interval)
    ((h.wkFn (I 0)).applyFn (e.applyFn Judges.here)))

def Δ (Γ : Env) (n : Nat) := (stage Γ n).bind (source 5)
def H := free 5
def under := lam TT.simplex fun z => fst (app H z)
def sectionOf := lam I fun i => lam I fun j =>
  lam (le j i) fun r => snd (app H (TT.triangleAt i j r))
theorem hTyped : Judges (Δ Γ n) (H 6) (Triangle.shape.fn (whole 6)) := .here

theorem projectTyped : Judges (stage Γ n) (project 5) (arr source partials 5) := by
  let E := Δ Γ n
  have e := hTyped Γ n
  have u : Judges E (under 6) (Family.triangles 6) :=
    .lam (Triangle.shapeTyped _) (((e.wkFn Triangle.shape).applyFn Judges.here).fst)
  have d := ((Family.pTyped Γ n).wk (source 5)).app u
  have v := ((((e.wkFn (I 0)).wkFn (I 0)).wkFn Triangular.order).applyFn
    (Triangular.pointTyped E)).snd
  have j : Judges E (sectionOf 6) (app P under 6) := by
    have g := Judges.lam (Judges.basic (g:=E) .interval)
      (Judges.lam (.basic .interval) (Judges.lam (Triangular.orderTyped E) v))
    exact g.conv d ((conversion _ _ 70).get (by decide +kernel)).down
  exact .lam (sourceTyped Γ n) (.pack ((partialsTyped Γ n).wk (source 5)) u j)

theorem restrictTyped : Judges (stage Γ n) (restriction 5) (arr partials boundary 5) := by
  have z : Judges ((stage Γ n).bind (partials 5)) (.var 0) (partials 6) := .here
  have t := (((Family.kTyped Γ n).wk (partials 5)).app z.fst).app z.snd
  exact .lam (partialsTyped Γ n) (.pack ((Family.boundaryTyped Γ n).wk (partials 5)) z.fst t)

theorem claimTyped0 : Judges (stage Γ 0) (term 0) (claim 5) := by
  have h := ((Actual.splitReady0 (stage Γ 0)).app (.basic .interval)).app (.basic .meet)
  exact (h.app (Family.xTyped Γ 0)).app (Family.aTyped Γ 0)
theorem claimTyped1 : Judges (stage Γ 1) (term 1) (claim 5) := by
  have h := ((Actual.splitReady1 (stage Γ 1)).app (.basic .interval)).app (.basic .meet)
  exact (h.app (Family.xTyped Γ 1)).app (Family.aTyped Γ 1)
end Literal
end RSTT.FlatParameters.Derivation.Promotion.Rho
