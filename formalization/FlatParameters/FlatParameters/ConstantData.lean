import FlatParameters.ConstantGraph

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

open Segment Loops

def givenType (n : Nat) := accessGraph n piT fun B z l u w v h a b e r _ =>
  arr (round B z l u w) (arr (honest B z l u w) (arr (isSource z l u) (arr (coords B z l w)
    (shaped n piT a b e z v r fun t _ g d _ _ _ =>
      needed a t g d B z v h l r u w))))

def givenBody (n : Nat) := lam (Loops.srcType n) fun S => lam (topType n) fun E =>
  lam (identityType n) fun I => lam (classifyType n) fun K => lam (turnType n) fun P =>
  lam (Constant.graphType n) fun D =>
  accessGraph n lam fun B z l u w v h a b e r k =>
  lam (round B z l u w) fun J => lam (honest B z l u w) fun L => lam (isSource z l u) fun U' => lam (coords B z l w) fun W =>
  shaped n lam a b e z v r fun t f g d i j c =>
    let use := fun op => Loops.toGraph op B z l u w v h a b e r k
    let start := app (use S) U'
    let stop := app (use E) W
    let loops := app (use I) L
    let exactAt := app (use K) L
    let op := bin (bin (bin (bin (bin (bin P a b) e t) f g) d i) j z) v r
    let both := app (bin (bin (bin op c B) h l) exactAt start) stop
    let near := bin (bin (bin (bin D B z) l u) w J) U' W
    let act := bin (bin (bin (bin near v h) a r) t f) g d
    bin act loops both

def givenInputs (n : Nat) := arr (Loops.srcType n) (arr (topType n) (arr (identityType n)
  (arr (classifyType n) (arr (turnType n) (arr (Constant.graphType n) (givenType n))))))
theorem givenBodyTyped : Every .empty (givenBody 0).read (givenInputs 0).read :=
  verified (t := givenBody 0) (a := givenInputs 0) 80 (by unfold derivable; decide +kernel)

def givenProof := bin (bin (bin (givenBody 0) (Loops.src 0) (topOp 0))
  (identityOp 0) (identify 0)) Loops.turn resolve
theorem givenTyped : Every .empty givenProof.read (givenType 0).read :=
  (((((givenBodyTyped.app Loops.srcTyped).app topOpTyped).app identityOpTyped).app
    identifyTyped).app Loops.turnTyped).app resolveTyped
end Constant
end RSTT.FlatParameters.Derivation
