import FlatParameters.SquareTransportGrid

/-! Evaluate the marked triangle criterion on both halves of an arbitrary square. -/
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

namespace Faces
open Transport35.Square (across verticalAt both)
open Transport35.Faces (expand)
def diagram (i a q : Form) := lam i fun j => mapTo i a (app q j)

def data (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (arr i (arr i i)) fun l =>
  k (Horn.lowerBound i b l) fun s => k (Horn.upperBound i e l) fun w =>
  k (all i fun j => Horn.ord l j j) fun h => k (mapType i) fun m =>
  k (U 1) fun x => k (arrow x) fun a =>
  k (condition i (Horn.tri i l) (Horn.lower i b l s) (Horn.upper i e l w)
    (Horn.thin i l h) m x a) (body i b e (Horn.tri i l) (Horn.lower i b l s)
      (Horn.upper i e l w) (Horn.thin i l h) m x a)

def rule := data all fun i b e _ _ _ _ m x a _ =>
  all (arr i (arr i x)) fun q => Transport35.Square.triangles i b e m (diagram i a q)

def proof := data lam fun i b e t _ _ _ m x a c =>
  lam (arr i (arr i x)) fun q =>
    let d := diagram i a q
    lam (grid i d) fun v =>
      let adjust := fun j z => expand i m (app d j) (app v j) z
      let lower := lam t fun z => two q (fst z) (fst (snd z))
      let upper := lam t fun z => two q (fst (snd z)) (fst z)
      let down := lam t fun z => two v (fst z) (fst (snd z))
      let up := lam t fun z => two v (fst (snd z)) (fst z)
      let compose := lam (across i m d v b) fun j =>
        lam (verticalAt m d v e) fun k => app (fst (three c lower down j)) (adjust e k)
      let cancel := lam (verticalAt m d v b) fun j =>
        lam (Transport35.Square.long i m d v) fun k =>
          app (snd (three c upper up (adjust b j))) k
      pair (Transport35.Square.both i b e m d v) compose cancel

theorem checked : Every .empty (proof 0) (rule 0) := validate (by unfold accepts; decide +kernel)
end Faces
end RSTT.FlatParameters.Derivation.SquareTransport
