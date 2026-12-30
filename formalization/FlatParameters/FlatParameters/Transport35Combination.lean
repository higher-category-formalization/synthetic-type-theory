import FlatParameters.Transport35Sweep

/-! Deduce preservation from the two-direction criterion on every
triangle. No assumption is made about strictness of chosen lifts. -/

namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

namespace Combination

def combine (n : Nat) :=
  lam (Faces.rule n) fun faces => lam (Sweep.rule n) fun sweep =>
  lam (U 0) fun i => lam i fun b => lam i fun e => lam (arr i (arr i i)) fun l =>
  lam (Horn.lowerBound i b l) fun s => lam (Horn.upperBound i e l) fun w =>
  lam (all i fun j => Horn.ord l j j) fun h => lam (GlueLift.mapType i) fun m =>
  lam (U n) fun x => lam (arrow (product x i)) fun a =>
    let j := Faces.condition i (Horn.tri i l) (Horn.lower i b l s) (Horn.upper i e l w)
      (Horn.thin i l h) m (product x i) a
    lam j fun c =>
      let need := five (six faces i b e l s w) h m x a c
      app (six sweep i b e m x a) need

def result (n : Nat) := Faces.settings n all fun i b e t p q r m x a =>
  arr (Faces.condition i t p q r m (product x i) a)
    (all (Sweep.supply i b m x a) (Sweep.outcome i b e m x a))

def args (n : Nat) := arr (Faces.rule n) (arr (Sweep.rule n) (result n))

theorem checked0 : Every .empty (combine 0 0) (args 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (combine 1 0) (args 1 0) :=
  validate (by unfold accepts; decide +kernel)
def op (n : Nat) := evaluate (combine n 0) (Faces.proof n 0) (Sweep.op n)
theorem ready0 : Every .empty (op 0) (result 0 0) :=
  (checked0.app Faces.checked0).app Sweep.ready0
theorem ready1 : Every .empty (op 1) (result 1 0) :=
  (checked1.app Faces.checked1).app Sweep.ready1

def specialize (n : Nat) := evaluate
  (evaluate (evaluate (evaluate (shift 0 (op n)) (I 0) (lo 0)) (hi 0) (.basic .meet))
    (.basic .botLe) (.basic .leTop)) (.basic .leSelf) (P 0)

def atInterval (n : Nat) := dataAt n all fun x a =>
  arr (Faces.condition I TT.simplex TT.edge01 TT.edge12 TT.diagonal P (product x I) a)
    (all (Sweep.supply I lo P x a) (preserves x a))

theorem typed (n : Nat) (hn : n = 0 ∨ n = 1) (k : Every .empty (op n) (result n 0)) (Γ : Env) :
    Judges Γ (specialize n) (atInterval n 0) := by
  have a := (((k.closed 0 Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have b := ((a.app (.basic .meet)).app (.basic .botLe)).app (.basic .leTop)
  rcases hn with rfl|rfl <;> exact (b.app (.basic .leSelf)).app (Promotion.DiagramTest.pTyped Γ)

end Combination
end RSTT.FlatParameters.Derivation.Transport35
