import FlatParameters.SliceAction
import FlatParameters.Recognition

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def turn (n : Nat) (a x y : Script) := lam (path x y) (reversePath n a x y)
def turnType (n : Nat) := piT (U n) fun a => piT a fun x => piT a fun y =>
  eqv (path x y) (path y x) (turn n a x y)
def turnBody (n : Nat) := lam (Slice.isInverse n) fun inv => lam (qinvType n) fun q =>
  lam (U n) fun a => lam a fun x => lam a fun y =>
    let k := bin (bin q (path x y) (path y x)) (turn n a x y) (turn n a y x)
    bin k (app (bin inv a x) y) (app (bin inv a y) x)
def turnArgs (n : Nat) := arr (Slice.isInverse n) (arr (qinvType n) (turnType n))
theorem turnBodyTyped : Every .empty (turnBody 0).read (turnArgs 0).read :=
  verified (t := turnBody 0) (a := turnArgs 0) 80 (by unfold derivable; decide +kernel)


def square (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  b (U n) fun a => b (U n) fun t => b (arr a t) fun f => b a fun y => b a (k a t f y)
def act (f x y : Script) := lam (path x y) (ap f)
def predicate (a f y : Script) := lam a fun z => path (app f z) (app f y)
def enc (n : Nat) (a f y x : Script) := encodePath n a (predicate a f y) y (refl (app f y)) x
def law (n : Nat) (a f y x p : Script) :=
  path (app (act f x y) (app (turn n a y x) p)) (app (enc n a f y x) p)
def comparisonType (n : Nat) := square n piT fun a _ f y x =>
  piT (path y x) (law n a f y x)
def comparison (n : Nat) := square n lam fun a _ f y x =>
  lam (path y x) fun p =>
    let m := lam a fun z => lam (path y z) (law n a f y z)
    elim n a y m (refl (refl (app f y))) x p
theorem comparisonTyped : Every .empty (comparison 0).read (comparisonType 0).read :=
  verified (t := comparison 0) (a := comparisonType 0) 80 (by unfold derivable; decide +kernel)



def reverseStep := app (turnBody 0) (Slice.inverseLaw 0)
def rev := Expr.two .app (shift 0 reverseStep.read) (qinvRule 0).read
theorem revTyped (Γ : Env) : Judges Γ rev (turnType 0).read := by
  have k : Judges Γ (shift 0 reverseStep.read)
      ((qinvType 0).read.fn (turnType 0).read) :=
    (turnBodyTyped.app Slice.inverseLawTyped).closed 0 Γ
  exact k.applyFn (qinv Γ 0)
end Arrow
end RSTT.FlatParameters.Derivation
