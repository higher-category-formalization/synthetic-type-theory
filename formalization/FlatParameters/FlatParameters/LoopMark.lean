import FlatParameters.LoopBoundary

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def matched (a t f g d z v r h l p q x : Script) :=
  let m := fiberT v h (bin l x x)
  let draw := lam m fun k => app r (fst k)
  prod (Inverses.turn a t f d z (app r p) m draw)
    (Inverses.turn a t g d z (app r q) m draw)
def markArgs (n : Nat) (op : Script → (Script → Script) → Script)
    (w : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  shape n op fun a b e t f g d =>
  op (U n) fun z => op (U n) fun v => op (Inverses.traces a z v) fun r =>
  op (U n) fun B => op (arr v B) fun h => op (endpts z B) fun l =>
  op (classify b e z v h l r) fun i =>
  op v fun p => op v fun q => op z fun x =>
    op (returning a b e t f g d z v r p q x) (w a b e t f g d z v r B h l i p q x)
def markType (n : Nat) := markArgs n piT fun a _ _ t f g d z v r _ h l _ p q x _ =>
  matched a t f g d z v r h l p q x

def mark (n : Nat) := markArgs n lam fun a _ _ t f g d z v r _ h l i p q x out =>
  let u := fst out
  let long := snd (snd (snd out))
  let k := fst long
  let m := fiberT v h (bin l x x)
  let draw := lam m fun w => app r (fst w)
  let tail := sig m fun w => Inverses.agree a d u (app draw w)
  let last := pair tail (pair m (fst k) (bin i x k)) (snd long)
  let mkTurn := fun face edge w =>
    let c := Inverses.turn a t face d z (app r edge) m draw
    pair c u (pair (prod (Inverses.agree a face u (app r edge)) tail) w last)
  pair (matched a t f g d z v r h l p q x)
    (mkTurn f p (fst (snd out))) (mkTurn g q (fst (snd (snd out))))
theorem markTyped : Every .empty (mark 0).read (markType 0).read :=
  verified (t := mark 0) (a := markType 0) 80 (by unfold derivable; decide +kernel)



end Loops
end RSTT.FlatParameters.Derivation
