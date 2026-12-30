import FlatParameters.PromotionCriterion
import FlatParameters.LocalPropositions

/-! Use the local edge on the bottom row as the predicate of admissible sides. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

open Corners.Trace
open Corners.Trace.Rows (D H A S)

def Q (d : Form) := lam (TT.dsections (bottom I lo d)) (TT.localEdge (bottom I lo d))
def M (d w : Form) := normalized d (select d w)
def shape := liftData I meet D
def predicate := arr (TT.dsections A) (U 0)
def mark := propAt I lo D (Q D)
def fixed := only I lo D (Q D)
def seg := Realization.segal A
def rez := Pointed.given A
def admit := belongs I lo low D (M D H) (Q D)
def compare := all (app A lo) fun x => TT.localEdge A (Rows.lhs D H x)
def input := reconstruct I lo meet low same uniq D (M D H) (Q D)
def output := universal I lo meet low same uniq D (Q D)

def moveOn :=
  move (free 0) (free 1) (free 2) (free 3) (free 4) (free 6) (free 7) (free 8) (free 9)
def moveType := liftData (free 0) (free 3) (free 8)

theorem moveChecked : Every Rows.scope.env (moveOn 10) (moveType 10) := by
  have h := ((check (colimits 100) Rows.scope (embed (moveOn 10)) (moveType 10)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

theorem moveTyped (Γ : Env) : Judges (Input.stage Γ) (M D H 2) (shape 2) := by
  have h : Rises 0 Rows.scope.env Rows.scope.env := by
    iterate 10 apply Rises.snoc
    exact Rises.empty 0 _
  exact (moveChecked h).replace (Rows.assignment Γ)

theorem qTyped (Γ : Env) : Judges (Input.stage Γ) (Q D 2) (predicate 2) :=
  ofOld (TT.checked 145 rfl) (Rows.ext Γ)

def param := arr (sideType (free 0) (free 1) (free 8)) (U 0)
def testScope := Rows.scope.bind (param 10)
def uniqueness := only (free 0) (free 1) (free 8) (free 10)
def holds := belongs (free 0) (free 1) (free 5) (free 8) moveOn (free 10)

theorem scopeRises : Rises 0 testScope.env testScope.env := by
  iterate 11 apply Rises.snoc
  exact Rises.empty 0 _

theorem inputMap (Γ : Env) : SubOK testScope.env (Input.stage Γ)
    (Transpose.add Rows.args (Q D 2)) :=
  @Transpose.extend _ _ _ _ .plain _ (Rows.assignment Γ) (qTyped Γ)

theorem uniquenessChecked : Every testScope.env (uniqueness 11) (.univ 0) := by
  have h := ((check (colimits 100) testScope (embed (uniqueness 11)) (.univ 0)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

theorem holdsChecked : Every testScope.env (holds 11) (.univ 0) := by
  have h := ((check (colimits 100) testScope (embed (holds 11)) (.univ 0)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

theorem fixedTyped (Γ : Env) : Judges (Input.stage Γ) (fixed 2) (.univ 0) :=
  (uniquenessChecked scopeRises).replace (inputMap Γ)
theorem admitTyped (Γ : Env) : Judges (Input.stage Γ) (admit 2) (.univ 0) :=
  (holdsChecked scopeRises).replace (inputMap Γ)

end RSTT.FlatParameters.Derivation.Promotion.Extension
