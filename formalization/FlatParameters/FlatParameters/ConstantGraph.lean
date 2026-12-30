import FlatParameters.ConstantReturn

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

open Segment

def coordinate (v h f : Script) := lam v fun w => app f (app h w)
def needed (a t g d B z v h l r f j : Script) := piT v fun q =>
  arr (Inverses.initial z (edges z B v h l) (app j (app h q)))
    (resolved a t g d z v r (coordinate v h f) (coordinate v h j) q)
def graph (n : Nat) (op : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script) :=
  Segment.signature n op fun B z l f j =>
    op (round B z l f j) fun K => op (Loops.isSource z l f) fun L => op (coords B z l j) fun R =>
    op (U n) fun v => op (arr v B) fun h => op (U n) fun a =>
    op (Inverses.traces a z v) fun r =>
    op (U n) fun t => op (arr a t) fun e => op (arr a t) fun g => op (arr a t) fun d =>
    let m := edges z B v h l
    let o := realize z B v h l r
    op (Inverses.units a z m o) fun w => op (Inverses.turning a t e g d z m o)
      (k B z l f j K L R v h a r t e g d w)

def graphType (n : Nat) := graph n piT fun B z l f j _ _ _ v h a r t _ g d _ _ =>
  needed a t g d B z v h l r f j
def graphBody (n : Nat) := lam (closeType n) fun H =>
  graph n lam fun B z l f j K L R v h a r t e g d w C =>
    let m := edges z B v h l
    let o := realize z B v h l r
    let A := coordinate v h f
    let T := coordinate v h j
    let k := bin (bin (bin (bin (bin H a t) e g) d z) m o) w C
    lam v fun q =>
      let x := app j (app h q)
      let y := app f (app h q)
      lam (Inverses.initial z m x) fun I =>
        let act := lam (fiberT v h (bin l x y)) fun p =>
          let q' := pair (fiberT v h (bin l y x)) q
            (reversePath n B (bin l y x) (app h q) (app K (app h q)))
          let H' := app (bin (bin k y x) q' p) I
          let b := app h (fst p)
          let along := fun F E u =>
            joinPath n z (app F b) (app F (bin l x y)) u (ap F (snd p)) (bin E x y)
          let tail := pair (pathsTo A T x y (fst p)) (along f L x) (along j R y)
          let uu := pair (sig v (pathsTo A T x y)) (fst p) tail
          pair (resolved a t g d z v r A T q) uu H'
        app act (fst (app I y))
def graphInputs (n : Nat) := arr (closeType n) (graphType n)
theorem graphBodyTyped : Every .empty (graphBody 0).read (graphInputs 0).read :=
  verified (t := graphBody 0) (a := graphInputs 0) 80 (by unfold derivable; decide +kernel)

def resolve := app (graphBody 0) close
theorem resolveTyped : Every .empty resolve.read (graphType 0).read :=
  graphBodyTyped.app closeTyped
end Constant
end RSTT.FlatParameters.Derivation
