import FlatParameters.DiagramJoin

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

def after (a v r c : Script) := lam v fun x => lam a fun i => app c (bin r x i)
def send (t c u : Script) := lam t fun i => app c (app u i)
def faithful (z c : Script) := piT z fun x => piT z fun y => arr (path (app c x) (app c y)) (path x y)

def params (n : Nat) (binder : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script) :=
  Compose.shape n binder fun a b e t f g d =>
    binder (U n) fun z => binder (U n) fun w => binder (arr z w) fun c =>
    binder (U n) fun v => binder (Inverses.traces a z v) (k a b e t f g d z w c v)
def diagramType (n : Nat) := params n piT fun a _ _ t f g d z w c v r =>
  piT v fun x => piT v fun y =>
    arr (result a t f g d z v r x y)
      (result a t f g d w v (after a v r c) x y)
def diagram (n : Nat) := params n lam fun a _ _ t f g d z w c v r =>
  lam v fun x => lam v fun y =>
  lam (result a t f g d z v r x y) fun s =>
    let h := send t c (fst s)
    let l := snd s
    let m := snd l
    let k := snd m
    let u := after a v r c
    let side := fun p => lam a fun j => ap c (app p j)
    let target := sig v fun q => Inverses.agree a d h (app u q)
    let last := pair target (fst k) (side (snd k))
    let right := prod (Inverses.agree a g h (app u y)) target
    let rest := pair right (side (fst m)) last
    let both := prod (Inverses.agree a f h (app u x)) right
    pair (result a t f g d w v u x y) h (pair both (side (fst l)) rest)

theorem diagramTyped : Every .empty (diagram 0).read (diagramType 0).read :=
  verified (t := diagram 0) (a := diagramType 0) 80 (by unfold derivable; decide +kernel)



end Trace
end RSTT.FlatParameters.Derivation
