import FlatParameters.LineLabels

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def table (i : Form) (k : Disjunction.Binder)
    (u : Form → Form → Form → Form → Form) :=
  k (U 0) fun t => k (arr i (arrow t)) fun d => k (arr i (arrow t)) fun e =>
    k (transformation i t d e) (u t d e)
def whole (i t d e h w : Form) :=
  three w (product i t d) (product i t e) (mapRow i t d h)
def family (i t d e h w : Form) := all t fun x =>
  three w (column i d x) (column i e x) (column i h x)
def close (i w : Form) :=
  table i all fun t d e h => arr (family i t d e h w) (whole i t d e h w)
def partialData (i p r s l j : Form) := table i all fun t d e h =>
  arr (inputs i r s l j t d) (arr (inputs i r s l j t e) (arr (eachColumn i p t d e h)
    (label i p r s l j (product i t d) (product i t e) (mapRow i t d h))))
def labels (i p r s l j t d e h : Form) := all t fun x =>
  label i p r s l j (column i d x) (column i e x) (column i h x)
def direct (i p r s l j : Form) := table i all fun t d e h =>
  arr (labels i p r s l j t d e h) (label i p r s l j (product i t d) (product i t e) (mapRow i t d h))
def groupingType := arr groupType (kinds all fun i p r s l j =>
  arr (partialData i p r s l j) (direct i p r s l j))
def grouping := lam groupType fun q => kinds lam fun i p r s l j =>
  lam (partialData i p r s l j) fun make => table i lam fun t d e h =>
  lam (labels i p r s l j t d e h) fun u =>
    let g := six q i p r s l j
    let a := three g t d (lam t fun x => fst (app u x))
    let b := three g t e (lam t fun x => fst (snd (app u x)))
    let c := lam t fun x => snd (snd (app u x))
    app (six make t d e h a b) c
theorem groupingChecked : Every .empty (grouping 0) (groupingType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
