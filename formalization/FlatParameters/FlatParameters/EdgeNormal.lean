import FlatParameters.MarkedPull
import FlatParameters.EdgeTape
import FlatParameters.EdgeRecognition

/-! Package the varying-height test as a predicate of a section.
Compute its pullback to any other shape by conversion. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Matching (iffT model)
open MarkedRows (obtainAt validAt)
open Promotion.DiagramTest (P)
def question (i : Form) := all (U 0) fun b => arr (arr b i)
  (all (arrow b) fun d => arr (rows b d) (U 0))
def ask (i o m r : Form) := lam (U 0) fun b => lam (arr b i) fun v =>
  lam (arrow b) fun d => lam (rows b d) (test b i o m r v d)
def Q := ask I lo meet self
def generic := ask model.i model.b model.m Matching.self
theorem qTyped (Γ : Env) : Judges Γ (Q 0) (question I 0) :=
  obtainAt (x:=generic 6) (t:=question model.i 6) Γ (by unfold validAt; decide +kernel)
def result (a b j d t v q : Form) :=
  iffT (four q b v d t)
    (four q a (slice a j v) (slice a j d) (slice a j t))
def normal (i o q : Form) :=
  family all fun a b j d t => all (arr b i) fun v =>
  arr (app (ortho a b j) (markedHeight b o v d t)) (result a b j d t v q)
def trivial (i p q : Form) :=
  all (arrow i) fun d => all (rows i d) fun t =>
    iffT (two p d t) (four q i (lam i id) d t)
theorem normBeta : Conv (tape I lo meet self 0) (normal I lo Q 0) := by
  iterate 7 apply Conv.bind (.refl _)
  exact ((conversion _ _ 60).get (by decide +kernel)).down
theorem trivialBeta : Conv (recognized I lo meet self P 0) (trivial I P Q 0) := by
  iterate 2 apply Conv.bind (.refl _)
  exact ((conversion _ _ 60).get (by decide +kernel)).down
theorem normalTyped (Γ : Env) : Judges Γ tapeOp (normal I lo Q 0) := by
  have h : Judges Γ (normal I lo Q 0) (.univ 1) :=
    obtainAt (x:=normal model.i model.b generic 6) (t:=.univ 1) Γ (by unfold validAt; decide +kernel)
  exact (tapeTyped Γ).conv h normBeta
def underP := Matching.setupScope.bind (preds model.i 6)
theorem trivialTyped (Γ : Env) : Judges Γ recognizeOp (trivial I P Q 0) := by
  let x := trivial model.i (free 6) generic 7
  have t := MarkedRows.checkedOpen (σ:=underP) (x:=x) (y:=.univ 1)
    (by unfold MarkedRows.validOpen x; decide +kernel)
  have e : Rises 0 underP.env underP.env := by
    intro j l a h
    rw [RelativeGluing.unshift]
    exact h
  have u := t e
  rw [RelativeGluing.unshift,RelativeGluing.unshift] at u
  have h : SubOK underP.env Γ (Transpose.add Matching.realize (P 0)) :=
    @Transpose.extend _ _ _ _ .plain _ (Matching.fits Γ) (Promotion.DiagramTest.pTyped Γ)
  exact (recognizeTyped Γ).conv (u.replace h) trivialBeta

end RSTT.FlatParameters.Derivation.EdgeComposition
