import FlatParameters.RhoTotalFaces

/-! The genuine map from a total triangle to the homotopy pullback of ordinary horns. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

def proof (n : Nat) := two (six (app (commute n) (map n)) I lo meet low Promotion.same uniq) X A
def boundary (h : Form) := face frame X A h
def triangle (h : Form) := diagram frame h
def edge (h : Form) := Form.fiber horns toBase (app res (triangle h))
def rho (n : Nat) := lam Literal.source fun h =>
  pair space (triangle h) (pair (edge h) (boundary h) (app (proof n) h))

namespace Open
open Pullback.Standard.Variables (i b x a d scope assignment checkAfter)
def faceTerm := face d x a (free 10)
theorem boundaryTyped0 (Γ : Env) : Judges (Δ Γ 0) (boundary H 6) (horns 6) :=
  checkAfter (u:=faceTerm 11) (t:=raw i b x a 11) ((Pullback.Standard.Variables.scope 0).bind (primary d x a 10))
    (SubOK.under (μ:=.plain) (b:=primary d x a 10)
      (assignment Γ 0 (Pullback.turnReady0.closed 0 _))) (by decide +kernel)
theorem boundaryTyped1 (Γ : Env) : Judges (Δ Γ 1) (boundary H 6) (horns 6) :=
  checkAfter (u:=faceTerm 11) (t:=raw i b x a 11) ((Pullback.Standard.Variables.scope 1).bind (primary d x a 10))
    (SubOK.under (μ:=.plain) (b:=primary d x a 10)
      (assignment Γ 1 (Pullback.turnReady1.closed 0 _))) (by decide +kernel)
end Open

variable (Γ : Env) (n : Nat)
theorem atInterval (hn : n = 0 ∨ n = 1)
    (j : Every .empty (commute n 0) (commuteType n 0))
    (k : Every .empty (map n 0) (law n 0)) :
    Judges (stage Γ n) (proof n 5) (all Literal.source (agreement frame X A) 5) := by
  have u := (j.app k).closed 0 (stage Γ n)
  have h := ((u.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)
  have v := ((h.app (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)
  rcases hn with rfl|rfl
  · exact (v.app (Family.xTyped Γ 0)).app (Family.aTyped Γ 0)
  · exact (v.app (Family.xTyped Γ 1)).app (Family.aTyped Γ 1)

theorem projectedTyped : Judges (Δ Γ n) (triangle H 6) (Family.triangles 6) := by
  have e := Literal.hTyped Γ n
  exact .lam (Triangle.shapeTyped _) (((e.wkFn Triangle.shape).applyFn Judges.here).fst)

variable (h : Judges (stage Γ n) (horns 5) (.univ n))
variable (v : Judges (stage Γ n) (Pullback.Standard.base 5) (.univ n))
variable (p : Judges (stage Γ n) (toBase 5) ((horns 5).fn (Pullback.Standard.base 5)))
variable (r : Judges (stage Γ n) (res 5) (arr Family.triangles Pullback.Standard.base 5))
include h v p r
theorem spaceTyped : Judges (stage Γ n) (space 5) (.univ n) := by
  let t := Family.triangles 5
  have z := (r.wk t).app (Triangular.feature Γ n)
  have f := Judges.sigma (Triangular.inputTyped Γ n) (fiberTyped (h.wk t) (v.wk t) (p.wkFn t) z)
  simp only [Nat.max_self] at f
  exact f

theorem rhoTyped
    (x : Judges (Δ Γ n) (boundary H 6) (horns 6))
    (m : Judges (stage Γ n) (proof n 5) (all Literal.source (agreement frame X A) 5)) :
    Judges (stage Γ n) (rho n 5) (arr Literal.source space 5) := by
  let t := Literal.source 5
  have y := projectedTyped Γ n
  have z := (r.wk t).app y
  have f := fiberTyped (h.wk t) (v.wk t) (p.wkFn t) z
  have e := (m.wk t).app (Literal.hTyped Γ n)
  exact .lam (Literal.sourceTyped Γ n)
    (.pack ((spaceTyped Γ n h v p r).wk t) y (.pack f x e))

omit h v p r
theorem spaceTyped0 : Judges (stage Γ 0) (space 5) (.univ 0) :=
  spaceTyped Γ 0 (hornsTyped0 Γ) (Pullback.Standard.Variables.baseTyped0 Γ)
    (projectionTyped0 Γ) (Pullback.Standard.Variables.resTyped0 Γ)
theorem rhoTyped0 : Judges (stage Γ 0) (rho 0 5) (arr Literal.source space 5) :=
  rhoTyped Γ 0 (hornsTyped0 Γ) (Pullback.Standard.Variables.baseTyped0 Γ)
    (projectionTyped0 Γ) (Pullback.Standard.Variables.resTyped0 Γ) (Open.boundaryTyped0 Γ)
    (atInterval Γ 0 (.inl rfl) commuteChecked0 mapChecked0)
theorem spaceTyped1 : Judges (stage Γ 1) (space 5) (.univ 1) :=
  spaceTyped Γ 1 (hornsTyped1 Γ) (Pullback.Standard.Variables.baseTyped1 Γ)
    (projectionTyped1 Γ) (Pullback.Standard.Variables.resTyped1 Γ)
theorem rhoTyped1 : Judges (stage Γ 1) (rho 1 5) (arr Literal.source space 5) :=
  rhoTyped Γ 1 (hornsTyped1 Γ) (Pullback.Standard.Variables.baseTyped1 Γ)
    (projectionTyped1 Γ) (Pullback.Standard.Variables.resTyped1 Γ) (Open.boundaryTyped1 Γ)
    (atInterval Γ 1 (.inr rfl) commuteChecked1 mapChecked1)
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
