import FlatParameters.SquareTransportChoices
import FlatParameters.SquareTransportFaces

/-! Obtain the composition rule from coherent choices and the comparison of lifts. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P pTyped)
open GlueLift (marks select unique mapType)
open Transport35.Square (horizontal diag sweep triangles grid picked)
open Transport35.Faces (condition)

namespace Derived
open GlueLift (atLines decode identify chosenLine compares)
open Choice (equation)

def settings (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (arr i (arr i i)) fun l =>
  k (Horn.lowerBound i b l) fun s => k (Horn.upperBound i e l) fun w =>
  k (all i fun j => Horn.ord l j j) fun h => k (mapType i) fun m =>
  k (GlueLift.pred i) fun u => k (GlueLift.pred i) fun o =>
  k (decode i b m u) fun get => k (identify i b m o) fun agree =>
  k (U 1) fun x => k (arrow x) fun a =>
  k (atLines i x u a) fun z => k (atLines i x o a) (body i b e l s w h m u o get agree x a z)
def rest (i b e t p q r m x a z : Form) :=
  arr (condition i t p q r m x a)
    (all (arr i (arr i x)) (equation i b e a z))
def rule := settings all fun i b e l s w h m _ _ get _ x a z _ =>
  rest i b e (Horn.tri i l) (Horn.lower i b l s) (Horn.upper i e l w)
    (Horn.thin i l h) m x a (lam (arr i x) fun u => two get (mapTo i a u) (app z u))
def proof := lam Choice.rule fun prove => lam Faces.rule fun faces =>
  settings lam fun i b e l s w h m _ _ get agree x a z v =>
    let k := six prove i b e m x a
    let pick := lam (arr i x) fun u => two get (mapTo i a u) (app z u)
    let test := lam (arr i x) fun u => two agree (mapTo i a u) (app v u)
    let tr := four (six faces i b e l s w) h m x a
    lam (condition i (Horn.tri i l) (Horn.lower i b l s) (Horn.upper i e l w)
      (Horn.thin i l h) m x a) fun c =>
      lam (arr i (arr i x)) fun q => four k pick test q (two tr c q)
def signature := arr Choice.rule (arr Faces.rule rule)
theorem checked : Every .empty (proof 0) (signature 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (proof 0) Choice.op (Faces.proof 0)
theorem ready : Every .empty op (rule 0) := (checked.app Choice.ready).app Faces.checked
end Derived
end RSTT.FlatParameters.Derivation.SquareTransport
