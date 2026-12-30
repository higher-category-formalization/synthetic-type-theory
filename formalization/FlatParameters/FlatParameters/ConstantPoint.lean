import FlatParameters.ConstantCollapse

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def compatible (a f g v A F G U : Script) :=
  piT v fun p =>
    prod (Inverses.agree a f (app U p) (app A (app F p)))
      (Inverses.agree a g (app U p) (app A (app G p)))
def good (a b e read r f j q : Script) :=
  let x := app j q
  let y := app f q
  prod (Inverses.constant a (app read y) (bin read x b))
    (piT a fun i => path (bin read (bin r q i) e) (bin read x i))

def params (n : Nat) (op : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script) :=
  Inverses.shapes n op fun a t c f g d h Z =>
  op (Inverses.diagrams a t c f g d h Z) fun R =>
  op a fun b => op a fun e => op (U n) fun z => op (U n) fun v =>
  op (arr z (arr a Z)) fun read => op (Inverses.traces a z v) fun r =>
  op (arr v z) fun F => op (arr v z) fun G => op (arr v (arr t Z)) fun T =>
  op (compatible a f d v read F G T) fun w => op v fun q =>
  op (good a b e read r F G q) fun u =>
  op (resolved a t g d z v r F G q) (k a t c f g d h Z R b e z v read r F G T w q u)
def pointType (n : Nat) := params n piT fun a _ _ _ _ _ _ _ _ _ _ _ _ read _ _ G _ _ q _ _ =>
  stationary a (app read (app G q))

def pointBody (n : Nat) := lam (sidesType n) fun L => lam (otherType n) fun O =>
  lam (collapseType n) fun H =>
  params n lam fun a t c f g d h Z R b e z _ read r F G T w q u p =>
    let x := app G q
    let y := app F q
    let P := fst (fst p)
    let left := bin (bin (bin (bin L a t) f d) Z z) read (app T P)
    let first := bin (bin (bin left (app F P) (app G P)) x y) b (fst (app w P))
    let A := bin (bin first (snd (app w P)) (fst (snd (fst p)))) (snd (snd (fst p))) (fst u)
    let right := bin (bin (bin (bin O a t) g d) Z z) read x
    let B := bin (bin right e (app r q)) (snd u) (snd p)
    let cmp := bin (bin (bin (bin H a t) c f) g d) h Z
    let C := bin (bin cmp R (bin read x b)) (bin read x e) (app read x)
    bin C A B
def pointInputs (n : Nat) := arr (sidesType n) (arr (otherType n)
  (arr (collapseType n) (pointType n)))
theorem pointBodyTyped : Every .empty (pointBody 0).read (pointInputs 0).read :=
  verified (t := pointBody 0) (a := pointInputs 0) 80 (by unfold derivable; decide +kernel)

def equality := app (bin (pointBody 0) (sides 0) (other 0)) (collapse 0)
theorem equalityTyped : Every .empty equality.read (pointType 0).read :=
  ((pointBodyTyped.app sidesTyped).app otherTyped).app collapseTyped
end Constant
end RSTT.FlatParameters.Derivation
