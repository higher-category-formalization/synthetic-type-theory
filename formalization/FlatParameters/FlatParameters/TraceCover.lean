import FlatParameters.TraceFaithful

/-! Composition is invariant under pointwise agreement of the represented traces in both directions. No equality of edge codes is used. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

def covers (a v r u s : Script) :=
  piT u fun y => sig v fun x => hom a (app r x) (app s y)

def changeArgs (n : Nat) (op : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script) :=
  shape n op fun a b e t f g d =>
  op (U n) fun z => op (U n) fun v => op (Inverses.traces a z v) fun r =>
  op (U n) fun u => op (Inverses.traces a z u) fun s =>
  op (covers a v r u s) fun l => op (covers a u s v r) fun h =>
  op (comp a b e t f g d z v r) (k a b e t f g d z v r u s l h)
def changeType (n : Nat) := changeArgs n piT fun a b e t f g d z _ _ u s _ _ _ =>
  comp a b e t f g d z u s

def changeOfIndex (n : Nat) := changeArgs n lam fun a b e t f g d z _ r u s l h c =>
  lam u fun x => lam u fun y => lam (path (bin s x e) (bin s y b)) fun p =>
    let i := app l x
    let j := app l y
    let q := joinPath n z (bin r (fst i) e) (bin s x e) (bin s y b) (app (snd i) e) p
    let k := joinPath n z (bin r (fst i) e) (bin s y b) (bin r (fst j) b) q
      (reversePath n z (bin r (fst j) b) (bin s y b) (app (snd j) b))
    let w := app (bin c (fst i) (fst j)) k
    let m := fst w
    let o := snd w
    let endSide := snd (snd o)
    let back := app h (fst endSide)
    let whisker := fun face elt idx side => lam a fun γ =>
      joinPath n z (app m (app face γ)) (bin r (fst idx) γ) (bin s elt γ)
        (app side γ) (app (snd idx) γ)
    let last := lam a fun γ =>
      joinPath n z (app m (app d γ)) (bin r (fst endSide) γ) (bin s (fst back) γ)
        (app (snd endSide) γ)
        (reversePath n z (bin s (fst back) γ) (bin r (fst endSide) γ) (app (snd back) γ))
    let target := sig u fun α => Inverses.agree a d m (app s α)
    let right := prod (Inverses.agree a g m (app s y)) target
    let both := prod (Inverses.agree a f m (app s x)) right
    pair (result a t f g d z u s x y) m (pair both (whisker f x i (fst o))
      (pair right (whisker g y j (fst (snd o))) (pair target (fst back) last)))

theorem changeOfIndexTyped : Every .empty (changeOfIndex 0).read (changeType 0).read :=
  verified (t := changeOfIndex 0) (a := changeType 0) 80 (by unfold derivable; decide +kernel)



end Trace
end RSTT.FlatParameters.Derivation
