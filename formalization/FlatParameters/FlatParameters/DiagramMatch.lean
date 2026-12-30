import FlatParameters.DiagramComposition

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Compose
open Script Sorting

def matchArgs (n : Nat) (op : Script → (Script → Script) → Script)
    (z : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  op (U n) fun a => op (arr a (U n)) fun k => op (arr a (U n)) fun p =>
  op (sec a k) fun l => op (sec a k) fun h => op (sec a k) fun s => op (sec a k) fun r =>
  op (carrier a k p) fun x => op (carrier a k p) (z a k p l h s r x)
def compareAt (n : Nat) := matchArgs n piT fun a _ _ l h s r x y =>
  arr (path s l) (arr (path r h)
    (arr (path (Segment.sample a x r) (Segment.sample a y s))
      (path (Segment.sample a x h) (Segment.sample a y l))))

def compareBody (n : Nat) := matchArgs n lam fun a k p l h s r x y =>
  let c := sec a p
  let act := fun f => asT (lam (sec a k) (Segment.sample a f)) (arr (sec a k) c)
  let u := Segment.sample a x r
  let v := Segment.sample a y s
  let w := Segment.sample a x h
  let z := Segment.sample a y l
  lam (path s l) fun b => lam (path r h) fun e => lam (path u v) fun t =>
    let left := reversePath n c u w (ap (act x) e)
    joinPath n c w v z (joinPath n c w u v left t) (ap (act y) b)

def matchType (n : Nat) := matchArgs n piT fun a _ _ l h s r x y =>
  arr (path s l) (arr (path r h)
    (arr (path (Segment.sample a x r) (Segment.sample a y s)) (coincides a l h x y)))

def matchBody (n : Nat) := lam (compareAt n) fun c =>
  matchArgs n lam fun a k p l h s r x y =>
    let u := Segment.sample a x h
    let v := Segment.sample a y l
    let f := app (bin (bin (bin (bin c a k) p l) h s) r x) y
    lam (path s l) fun b => lam (path r h) fun e =>
    lam (path (Segment.sample a x r) (Segment.sample a y s)) fun t =>
      app (happly n a p u v) (app (bin f b e) t)
def matchInputs (n : Nat) := arr (compareAt n) (matchType n)

theorem compareBodyTyped : Every .empty (compareBody 0).read (compareAt 0).read :=
  verified (t := compareBody 0) (a := compareAt 0) 80 (by unfold derivable; decide +kernel)

theorem matchBodyTyped : Every .empty (matchBody 0).read (matchInputs 0).read :=
  verified (t := matchBody 0) (a := matchInputs 0) 80 (by unfold derivable; decide +kernel)


def across := app (matchBody 0) (compareBody 0)
theorem acrossTyped : Every .empty across.read (matchType 0).read := matchBodyTyped.app compareBodyTyped
end Compose
end RSTT.FlatParameters.Derivation
