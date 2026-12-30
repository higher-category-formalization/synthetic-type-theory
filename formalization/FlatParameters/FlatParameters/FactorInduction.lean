import FlatParameters.FactorBoundary

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor
open Script Sorting Selection

def inductionData (n : Nat) (bind : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun s => bind (U n) fun a => bind (arr s a) fun p =>
  bind (arr s (U n)) fun q => bind (arr (marked s p q) (U n)) (k s a p q)
def atMark (s p q m y : Script) := piT (app q (fst y)) fun l =>
  app m (pair (marked s p q) y l)
def cases (s p q m : Script) := piT s fun f => piT s fun g => piT (paths p f g) fun h =>
  atMark s p q m (sides s p f g h)
def eliminateType (n : Nat) := inductionData n piT fun s _ p q m =>
  arr (cases s p q m) (piT (marked s p q) (app m))


open Promotion.Restricted
def inductionBody (n : Nat) := lam (etaType n) fun repack =>
  inductionData n lam fun s a p q m => lam (cases s p q m) fun k =>
    let b := boundary s p
    let point := lam b fun z =>
      let v := app (bin k (fst z) (fst (snd z))) (snd (snd z))
      let e := bin (bin (bin repack a s) s p) p z
      transport n b (lam b (atMark s p q m)) (rebuild s s p p z) v z e
    lam (marked s p q) fun z => split z m point
def inductionArgs (n : Nat) := arr (etaType n) (eliminateType n)
theorem inductionBodyTyped : Every .empty (inductionBody 0).read (inductionArgs 0).read :=
  verified (t := inductionBody 0) (a := inductionArgs 0) 80 (by unfold derivable; decide +kernel)


def eliminate := app (inductionBody 0) (Promotion.Restricted.restore 0)
theorem eliminateTyped : Every .empty eliminate.read (eliminateType 0).read :=
  inductionBodyTyped.app restoreChecked
end Factor
end RSTT.FlatParameters.Derivation
