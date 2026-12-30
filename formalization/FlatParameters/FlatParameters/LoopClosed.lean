import FlatParameters.LoopCorner

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

def atBoth (v r b e x : Script) :=
  sig v fun k => prod (path (bin r k b) x) (path (bin r k e) x)
def returning (a b e t f g d z v r p q x : Script) :=
  let c := atBoth v r b e x
  let via := lam c fun k => app r (fst k)
  sig (arr t z) fun u =>
    prod (Inverses.agree a f u (app r p)) (prod (Inverses.agree a g u (app r q))
      (sig c fun k => Inverses.agree a d u (app via k)))

def forShape (n : Nat) (op : Script → (Script → Script) → Script)
    (l : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script) :=
  shape n op fun a b e t f g d =>
  op (path (app d b) (app f b)) fun i => op (path (app d e) (app g e)) fun j =>
  op (U n) fun z => op (U n) fun v => op (Inverses.traces a z v) fun r =>
  op (comp a b e t f g d z v r) (l a b e t f g d i j z v r)

def ends (z v r b e : Script) (op : Script → (Script → Script) → Script)
    (l : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  op v fun p => op v fun q => op z fun x => op z fun y =>
  op (path (bin r p b) x) fun u => op (path (bin r p e) y) fun w =>
  op (path (bin r q b) y) fun i => op (path (bin r q e) x) (l p q x y u w i)

def closeType (n : Nat) := forShape n piT fun a b e t f g d _ _ z v r _ =>
  ends z v r b e piT fun p q x _ _ _ _ _ =>
    returning a b e t f g d z v r p q x
def closeBody (n : Nat) := lam (cornerType n) fun H => lam (meetType n) fun W =>
  forShape n lam fun a b e t f g d i j z v r C =>
  ends z v r b e lam fun p q x y α β γ δ =>
    let l := bin (bin (bin W z (bin r p e)) (bin r q b) y) β γ
    let out := app (bin C p q) l
    let u := fst out
    let left := fst (snd out)
    let right := fst (snd (snd out))
    let long := snd (snd (snd out))
    let k := fst long
    let cornerAt := fun h s w m v' endAt =>
      let h0 := bin (bin (bin H a t) d h) s w
      let h1 := bin (bin h0 z u) (app r k) (app r m)
      bin (bin h1 x (snd long)) v' endAt
    let start := cornerAt f b i p left α
    let stop := cornerAt g e j q right δ
    let c := atBoth v r b e x
    let w := pair c k (pair (prod (path (bin r k b) x) (path (bin r k e) x)) start stop)
    let via := lam c fun y => app r (fst y)
    let tail := sig c fun s => Inverses.agree a d u (app via s)
    let rest := prod (Inverses.agree a g u (app r q)) tail
    let both := prod (Inverses.agree a f u (app r p)) rest
    pair (returning a b e t f g d z v r p q x) u
      (pair both left (pair rest right (pair tail w (snd long))))
def closeInputs (n : Nat) := arr (cornerType n) (arr (meetType n) (closeType n))
theorem closeBodyTyped : Every .empty (closeBody 0).read (closeInputs 0).read :=
  verified (t := closeBody 0) (a := closeInputs 0) 80 (by unfold derivable; decide +kernel)


def close := bin (closeBody 0) (corner 0) (meetAt 0)
theorem closeTyped : Every .empty close.read (closeType 0).read :=
  (closeBodyTyped.app cornerTyped).app meetAtTyped
end Loops
end RSTT.FlatParameters.Derivation
