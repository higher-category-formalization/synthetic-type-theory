import FlatParameters.GlobalExt
import FlatParameters.IntervalSorting

/-! Restriction of squares detects any small test on triangles. The test
may depend on the whole triangle, so no judgmental boundary equalities
are required from the sorting retraction. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

namespace Unsort
open Script Sorting

def cut (t q : Script) := lam t fun z => bin q (fst z) (fst (snd z))
def sorted (s z : Script) := bin s (fst z) (fst (snd z))
def triangleType (n : Nat) (i t : Script) :=
  piT (U n) fun x => piT (arr (arr t x) (U 0)) fun p =>
    arr (piT (arr i (arr i x)) fun q => app p (cut t q)) (piT (arr t x) (app p))

def sortRule (t s : Script) := piT t fun z => path z (sorted s z)

def arguments (n : Nat) :=
  arr (extTypeAt 0 n) (piT (U 0) fun i => piT (op i) fun m =>
    let t := triangle i m
    piT (arr i (arr i t)) fun s => arr (sortRule t s) (triangleType n i t))

def body (n : Nat) := lam (extTypeAt 0 n) fun ext =>
  lam (U 0) fun i => lam (op i) fun m =>
  let t := triangle i m
  lam (arr i (arr i t)) fun s => lam (sortRule t s) fun e =>
    lam (U n) fun x => lam (arr (arr t x) (U 0)) fun p =>
      lam (piT (arr i (arr i x)) fun q => app p (cut t q)) fun h =>
      lam (arr t x) fun f =>
        let q := lam i fun a => lam i fun b => app f (bin s a b)
        let v := lam t fun z => ap f (asT (reversePath 0 t z (sorted s z) (app e z)) (path (sorted s z) z))
        let k := app (bin (bin ext t (lam t fun _ => x)) (cut t q) f) v
        transport 0 (arr t x) p (cut t q) (app h q) f k

theorem checked0 : Every .empty (body 0).read (arguments 0).read :=
  verified (t := body 0) (a := arguments 0) 90 (by unfold derivable; decide +kernel)
theorem checked1 : Every .empty (body 1).read (arguments 1).read :=
  verified (t := body 1) (a := arguments 1) 90 (by unfold derivable; decide +kernel)

def applyAt (n : Nat) (e : Expr) :=
  evaluate (evaluate (.two .app (shift 0 (body n).read) e) Triangle.I (.basic .meet))
    Triangle.ordering Triangle.retraction

end Unsort
open Form

def unsortType (n : Nat) := all (U n) fun x => all (arr (arr TT.simplex x) (U 0)) fun p =>
  arr (all (arr I (arr I x)) fun q => app p (lam TT.simplex fun z => app (app q (fst z)) (fst (snd z))))
    (all (arr TT.simplex x) (app p))

def unsort (n : Nat) := Unsort.applyAt n (if n = 0 then shift 0 extProof.read else GlobalChoice.enlarge)
theorem unsortTyped0 (Γ : Env) : Judges Γ (unsort 0) (unsortType 0 0) := by
  have a := (Unsort.checked0.closed 0 Γ).app (functionExtensionality Γ 0)
  exact (((a.app (.basic .interval)).app (.basic .meet)).app
    (Triangle.orderingTyped Γ)).app (Triangle.retractionTyped Γ)
theorem unsortTyped1 (Γ : Env) : Judges Γ (unsort 1) (unsortType 1 0) := by
  have a := (Unsort.checked1.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)
  exact (((a.app (.basic .interval)).app (.basic .meet)).app
    (Triangle.orderingTyped Γ)).app (Triangle.retractionTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
