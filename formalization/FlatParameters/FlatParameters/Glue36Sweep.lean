import FlatParameters.Glue36Reindex
import FlatParameters.Transport35Combination

/-! Use the transport theorem on the square over a moving interval segment. The test on the square is pulled back from the original family. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Surface
open Transport35.Faces (condition)
open Transport35.Square
open GlueLift (mapType select)
def plane (i _x a u : Form) := lam i fun j => lam i fun k => app a (two u j k)
def lifts (i b m x a : Form) := all (arr i x) fun l =>
  GlueLift.select i b (mapTo i a l) (app m (mapTo i a l))
def pick (i u w : Form) := lam i fun j => app w (app u j)
def result (i b e m x a : Form) :=
  all (lifts i b m x a) fun w => all (arr i (arr i x)) fun u =>
    carryAlong i b e m (plane i x a u) (pick i u w)
def rule (n : Nat) := Transport35.Faces.settings n all fun i b e t p q r m x a =>
  arr (condition i t p q r m (product x i) a) (result i b e m (product x i) a)

def body (n : Nat) := lam (Transport35.Combination.result 0) fun sweep =>
  lam (U 0) fun i => lam i fun b => lam i fun e => lam (arr i (arr i i)) fun l =>
  lam (Horn.lowerBound i b l) fun s => lam (Horn.upperBound i e l) fun w =>
  lam (all i fun j => Horn.ord l j j) fun h => lam (mapType i) fun m =>
  lam (U n) fun x => lam (arrow (product x i)) fun a =>
    let t := Horn.tri i l
    let p := Horn.lower i b l s
    let q := Horn.upper i e l w
    let r := Horn.thin i l h
    lam (condition i t p q r m (product x i) a) fun c =>
    lam (lifts i b m (product x i) a) fun chosen => lam (arr i (arr i (product x i))) fun u =>
      let d := lam (product i i) fun z => app a (two u (fst z) (snd z))
      let f := lam (arr t (product i i)) fun z =>
        app c (lam t fun y => two u (fst (app z y)) (snd (app z y)))
      let g := five (six sweep i b e l s w) h m i d f
      two g (pick i u chosen) (lam i id)
def args (n : Nat) := arr (Transport35.Combination.result 0) (rule n)
theorem checked0 : Every .empty (body 0 0) (args 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (body 1 0) (args 1 0) :=
  validate (by unfold accepts; decide +kernel)
def op (n : Nat) := Expr.two .app (body n 0) (Transport35.Combination.op 0)
theorem ready0 : Every .empty (op 0) (rule 0 0) :=
  checked0.app Transport35.Combination.ready0
theorem ready1 : Every .empty (op 1) (rule 1 0) :=
  checked1.app Transport35.Combination.ready0
end Surface

end RSTT.FlatParameters.Derivation.Glue36
