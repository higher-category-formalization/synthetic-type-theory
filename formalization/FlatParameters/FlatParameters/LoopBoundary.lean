import FlatParameters.LoopClosed

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def isSource (z l f : Script) := piT z fun x => piT z fun y => path (app f (bin l x y)) x
def starts (b z m r : Script) := piT z fun x => piT z fun y => piT (bin m x y) fun k =>
  path (app (app (bin r x y) k) b) x

def classify (b e z v h l r : Script) :=
  piT z fun x => piT (atBoth v r b e x) fun w => path (app h (fst w)) (bin l x x)
def srcType (n : Nat) := accessGraph n piT fun B z l f _ v h _ b _ r _ =>
  arr (isSource z l f) (starts b z (edges z B v h l) (realize z B v h l r))
def src (n : Nat) := accessGraph n lam fun _ z l f _ v h _ b _ r k =>
  lam (isSource z l f) fun c => lam z fun x => lam z fun y =>
  lam (fiberT v h (bin l x y)) fun p =>
    let s := bin r (fst p) b
    let m := app f (app h (fst p))
    let d := app f (bin l x y)
    let w := app (fst k) (fst p)
    let q := joinPath n z m d x (ap f (snd p)) (bin c x y)
    joinPath n z s m x w q

def classifyType (n : Nat) := accessGraph n piT fun B z l f g v h _ b e r _ =>
  arr (honest B z l f g) (classify b e z v h l r)
def identify (n : Nat) := accessGraph n lam fun B z l f g v h _ b e r k =>
  lam (honest B z l f g) fun j =>
  lam z fun x => lam (atBoth v r b e x) fun w =>
    let p := fst w
    let atEnd := fun d s a t =>
      let u := app d (app h p)
      let y := bin r p s
      joinPath n z u y x (reversePath n z y u (app a p)) t
    let left := atEnd f b (fst k) (fst (snd w))
    let right := atEnd g e (fst (snd k)) (snd (snd w))
    bin (app (bin j (app h p) x) x) left right

theorem srcTyped : Every .empty (src 0).read (srcType 0).read :=
  verified (t := src 0) (a := srcType 0) 80 (by unfold derivable; decide +kernel)

theorem identifyTyped : Every .empty (identify 0).read (classifyType 0).read :=
  verified (t := identify 0) (a := classifyType 0) 80 (by unfold derivable; decide +kernel)



end Loops
end RSTT.FlatParameters.Derivation
