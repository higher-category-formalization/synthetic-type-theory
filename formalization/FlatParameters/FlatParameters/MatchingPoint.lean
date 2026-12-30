import FlatParameters.MatchingTest

/-! Read the value of a marking on the diagonal at the
initial endpoint. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def identical := lam quasi fun inv => lam (U 0) fun a =>
  let k := lam a id
  let h := lam a refl
  six inv a a k k h h
def identicalType := all (U 0) fun a => isEquiv a a (lam a id)
theorem identicalChecked : Every .empty (identical 0) (arr quasi identicalType 0) :=
  validate (by unfold accepts; decide +kernel)
def idOp := Expr.two .app (identical 0) (qinvRule 0).read
theorem idTyped (Γ : Env) : Judges Γ idOp (identicalType 0) := by
  have k : Judges Γ (identical 0) (arr quasi identicalType 0) := identicalChecked.closed 0 Γ
  have q : Judges Γ (qinvRule 0).read (quasi 0) := qinv Γ 0
  exact k.app q

def pointLabel (d : Frame) (a f : Form) := lam d.i fun i =>
  lam (app a i) fun v => arr (eq i d.b) (eq v (app f i))
def pointTest (d : Frame) (f t : Form) := lam d.i fun i => eq (app t i) (app f i)
def pointMark (d : Frame) (a f : Form) := lam (d.sectionOf a) fun t =>
  eq (app t d.b) (app f d.b)
def pointTerm := lam readGoal fun convert => lam basedType fun use => lam identicalType fun unit =>
  familyParams lam fun d a f =>
    let t := d.sectionOf a
    let compare := lam t fun h => atBase d.i d.b (pointTest d f h)
    let ready := lam t fun h => four use d.i d.b d.s (pointTest d f h)
    let collect := six convert d.i a (pointLabel d a f) t (pointMark d a f) (lam t id)
    three collect compare (app unit t) ready

def pointType := familyParams all fun d a f =>
  isEquiv (alongLine d a f) (pointed d a f) (pointedMap d a f)
def pointArgs := arr readGoal (arr basedType (arr identicalType pointType))
theorem pointChecked : Every .empty (pointTerm 0) (pointArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def pointOp := Expr.two .app (evaluate (pointTerm 0) readOp basedOp) idOp
theorem pointTyped (Γ : Env) : Judges Γ pointOp (pointType 0) := by
  have k : Judges Γ (pointTerm 0) (pointArgs 0) := pointChecked.closed 0 Γ
  exact ((k.app (readTyped Γ)).app (basedTyped Γ)).app (idTyped Γ)

end RSTT.FlatParameters.Derivation.Matching
