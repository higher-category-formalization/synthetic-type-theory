import FlatParameters.LoopMark

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def onGraph (n : Nat) (op : Script → (Script → Script) → Script)
    (w : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script) :=
  forShape n op fun a b e t f g d i j z v r c =>
  op (U n) fun B => op (arr v B) fun h => op (endpts z B) fun l =>
  op (classify b e z v h l r) fun k =>
    let m := edges z B v h l
    let y := realize z B v h l r
    op (starts b z m y) fun s => op (Inverses.atTop a e z m y)
      (w a b e t f g d i j z v r c B h l k s)
def turnType (n : Nat) := onGraph n piT fun a _ _ t f g d _ _ z v r _ B h l _ _ _ =>
  Inverses.turning a t f g d z (edges z B v h l) (realize z B v h l r)
def turnBody (n : Nat) := lam (closeType n) fun O => lam (markType n) fun P =>
  onGraph n lam fun a b e t f g d i j z v r c B h l k start stop =>
    let shapes := fun w => app (bin (bin (bin w a b) e t) f g) d
    let α := app (bin (bin (shapes O) i j) z v) r
    let β := app (bin (bin (bin (shapes P) z v) r B) h l) k
    let m := edges z B v h l
    let draw := realize z B v h l r
    lam z fun x => lam z fun y => lam (fiberT v h (bin l x y)) fun p =>
    lam (fiberT v h (bin l y x)) fun q =>
      let build := fun x y p q =>
        let a1 := bin (bin (app α c) (fst p) (fst q)) x y
        let a2 := bin a1 (app (bin start x y) p) (app (bin stop x y) p)
        let a3 := bin a2 (app (bin start y x) q) (app (bin stop y x) q)
        bin (bin β (fst p) (fst q)) x a3
      let edge := app (bin draw x y) p
      let goal := prod (Inverses.turn a t f d z edge (bin m x x) (bin draw x x))
        (Inverses.turn a t g d z edge (bin m y y) (bin draw y y))
      pair goal (fst (build x y p q)) (snd (build y x q p))
def turnInputs (n : Nat) := arr (closeType n) (arr (markType n) (turnType n))
theorem turnBodyTyped : Every .empty (turnBody 0).read (turnInputs 0).read :=
  verified (t := turnBody 0) (a := turnInputs 0) 80 (by unfold derivable; decide +kernel)


def turn := bin (turnBody 0) close (mark 0)
theorem turnTyped : Every .empty turn.read (turnType 0).read :=
  (turnBodyTyped.app closeTyped).app markTyped
end Loops
end RSTT.FlatParameters.Derivation
