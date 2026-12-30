import FlatParameters.ShortActionRule
import FlatParameters.ShortSquare

namespace RSTT.FlatParameters.ShortAction
open TT TT.Form Derivation LocalSelection TransportStart TransportStart.Action
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

open TransportFactor
def onTriangle (f t : Form) := lam I fun i => lam I fun j => lam (Form.le j i) fun p =>
  app (app f i) (app (app₂ t i j) p)
def move (h z : Form) := app (app h (TT.side (fst z))) (snd z)
def transform (a b f h : Form) :=
  lam (flagged a) fun z => pair (flagged b) (onTriangle f (fst z)) (move h z)
def before := flagged A 4
def afterT := flagged B 4
def varT := before :: baseData
def field := onTriangle F (fst z)
def carried := transform A B F H 4
def mov := move H z
def received := TT.localEdge B (Action.post F (TT.side (fst z)))
def expected := TT.localEdge B (TT.side field)
def postSections := lam (TT.dsections A) (Action.post F)
def sa := TT.dsections A 4
def sb := TT.dsections B 4
def ps := postSections 4

theorem beforeTyped (Γ : Env) : Judges (context Γ) before (.univ 0) :=
  (((TransportHorn.flagTyped Γ).wk edge).wk transformations).wk preservation
theorem afterTyped (Γ : Env) : Judges (context Γ) afterT (.univ 0) :=
  ((TransportHorn.flagTyped (Γ.bind edge)).wk transformations).wk preservation
theorem sideBeta : Conv (TT.side field 5) (Action.post F (TT.side (fst z)) 5) :=
  ((conversion _ _ 20).get (by decide +kernel)).down
theorem memberBeta : Conv (expected 5) (received 5) := by
  have r : Conv (app (take B) (TT.side field) 5) (app (take B) (Action.post F (TT.side (fst z))) 5) :=
    .two (.refl _) sideBeta
  exact .trans (Conv.symm .beta) (.trans r .beta)
def atTriangle (Γ : Env) := (context Γ).bind before
theorem valid (Γ : Env) : Extends (atTriangle Γ) varT := Extends.bind (legal Γ) _
theorem fieldTyped (Γ : Env) : Judges (atTriangle Γ) (field 5) (TT.dtriangle B 5) :=
  ofOld (g:=varT) (TT.checked 130 (by decide +kernel)) (valid Γ)
theorem movedTyped (Γ : Env) : Judges (atTriangle Γ) (mov 5) (received 5) :=
  ofOld (g:=varT) (TT.checked 130 (by decide +kernel)) (valid Γ)
theorem expectedTyped (Γ : Env) : Judges (atTriangle Γ) (expected 5) (.univ 0) :=
  ofOld (g:=varT) (TT.checked 130 (by decide +kernel)) (valid Γ)
theorem carriedTyped (Γ : Env) : Judges (context Γ) carried (before.fn afterT) :=
  .lam (beforeTyped Γ) (.pack ((afterTyped Γ).wk before) (fieldTyped Γ)
    ((movedTyped Γ).conv (expectedTyped Γ) memberBeta.symm))
theorem psTyped (Γ : Env) : Judges (context Γ) ps (sa.fn sb) :=
  ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)
end RSTT.FlatParameters.ShortAction
