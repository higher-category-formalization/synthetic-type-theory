import FlatParameters.SegmentPath

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def below (n : Nat) (a m s d i j : Script) :=
  joinPath n a (bin m (bin m j i) i) (bin m j (bin m i i)) (bin m j i)
    (app (bin s j i) i) (ap (app m j) (app d i))

def slice (a m : Script) := piT a (Sorting.fiber a m)
def cut (n : Nat) (a m s d : Script) := lam a fun j => lam a fun i =>
  pt a m i (bin m j i) (below n a m s d i j)
def start (a m b l : Script) := lam a fun i => pt a m i b (app l i)
def finish (a m d : Script) := lam a fun i => pt a m i i (app d i)

def cuts (n : Nat) (bind : Script → (Script → Script) → Script)
    (w : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (op a) fun m => bind (assoc a m) fun s =>
  bind (idem a m) fun d => bind (unique a m) fun u =>
  bind a (w a m s d u)
def cutType (n : Nat) := piT (U n) fun a => piT (op a) fun m =>
  arr (assoc a m) (arr (idem a m) (arr a (slice a m)))
def cutTerm (n : Nat) := lam (U n) fun a => lam (op a) fun m =>
  lam (assoc a m) fun s => lam (idem a m) (cut n a m s)
def startType (n : Nat) := cuts n piT fun a m s d _ b =>
  piT (lower a m b) fun l => path (app (cut n a m s d) b) (start a m b l)
def finishType (n : Nat) := cuts n piT fun a m s d _ e =>
  arr (upper a m e) (arr (comm a m) (path (app (cut n a m s d) e) (finish a m d)))

def startBody (n : Nat) := lam (pathType n) fun k => lam (extType n) fun ext =>
  cuts n lam fun a m s d u b =>
    lam (lower a m b) fun l =>
      let q := bin ext a (lam a (Sorting.fiber a m))
      app (bin q (app (cut n a m s d) b) (start a m b l)) (lam a fun i =>
        let w := bin (bin (bin k a m) u i) (bin m b i) (below n a m s d i b)
        app (bin w b (app l i)) (app l i))

def finishBody (n : Nat) := lam (pathType n) fun k => lam (extType n) fun ext =>
  cuts n lam fun a m s d u e =>
    lam (upper a m e) fun h => lam (comm a m) fun c =>
      let q := bin ext a (lam a (Sorting.fiber a m))
      app (bin q (app (cut n a m s d) e) (finish a m d)) (lam a fun i =>
        let w := bin (bin (bin k a m) u i) (bin m e i) (below n a m s d i e)
        let p := joinPath n a (bin m e i) (bin m i e) i (bin c e i) (app h i)
        app (bin w i p) (app d i))
def startInputs (n : Nat) := arr (pathType n) (arr (extType n) (startType n))
def finishInputs (n : Nat) := arr (pathType n) (arr (extType n) (finishType n))

theorem cutTermTyped : Every .empty (cutTerm 0).read (cutType 0).read :=
  verified (t := cutTerm 0) (a := cutType 0) 80 (by unfold derivable; decide +kernel)

theorem startBodyTyped : Every .empty (startBody 0).read (startInputs 0).read :=
  verified (t := startBody 0) (a := startInputs 0) 80 (by unfold derivable; decide +kernel)

theorem finishBodyTyped : Every .empty (finishBody 0).read (finishInputs 0).read :=
  verified (t := finishBody 0) (a := finishInputs 0) 80 (by unfold derivable; decide +kernel)


def atStart := bin (startBody 0) (compare 0) extProof
def atFinish := bin (finishBody 0) (compare 0) extProof
theorem atStartTyped : Every .empty atStart.read (startType 0).read :=
  (startBodyTyped.app compareTyped).app funext
theorem atFinishTyped : Every .empty atFinish.read (finishType 0).read :=
  (finishBodyTyped.app compareTyped).app funext

end Segment
end RSTT.FlatParameters.Derivation
