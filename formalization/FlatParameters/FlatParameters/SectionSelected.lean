import FlatParameters.SectionPackage

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GlueLift (marks unique)
open RelativeGluing (rows)
def choices := lineData all fun i b p t d _ =>
  arr (productWith i p) (GlueLift.select i b (product i t d) (app p (product i t d)))
def choicesBody := lam weakRule fun weak => lam liftRule fun lift =>
  lineData lam fun i b p t d s => lam (productWith i p) fun u =>
    let a := product i t d
    let k := five weak i b a (app p a) (labels i p t d)
    two k (two u t d) (six lift i b p t d s)
def splitRule := lineData all fun i b p t d _ =>
  let a := product i t d
  arr (productWith i p) (arr (unique i b a (app p a))
    (all (values i t d) fun v => arr (two p a v) (each i p t d v)))
def retainBody := lam strongRule fun strong => lam liftRule fun lift =>
  lineData lam fun i b p t d s => lam (productWith i p) fun u =>
    let a := product i t d
    let k := five strong i b a (app p a) (labels i p t d)
    two k (two u t d) (six lift i b p t d s)
def choicesArgs := arr weakRule (arr liftRule choices)
def splitArgs := arr strongRule (arr liftRule splitRule)
theorem choicesBodyChecked : Every .empty (choicesBody 0) (choicesArgs 0) :=
  validate (by unfold accepts; decide +kernel)

theorem retainBodyChecked : Every .empty (retainBody 0) (splitArgs 0) :=
  validate (by unfold accepts; decide +kernel)


def chosenOp := evaluate (choicesBody 0) (weakBody 0) liftOp
def splitOp := evaluate (retainBody 0) (strongBody 0) liftOp
theorem chosenReady : Every .empty chosenOp (choices 0) :=
  (choicesBodyChecked.app weakBodyChecked).app liftReady
theorem splitReady : Every .empty splitOp (splitRule 0) :=
  (retainBodyChecked.app strongBodyChecked).app liftReady
end RSTT.FlatParameters.Derivation.SectionProduct
