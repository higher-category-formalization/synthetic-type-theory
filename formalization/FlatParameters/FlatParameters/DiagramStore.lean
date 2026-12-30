import FlatParameters.DiagramSides

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Compose
open Script Sorting

def outputType (n : Nat) := withSections n piT fun a _ _ t f g d k j _ p x y _ =>
  result a t f g d (sec a p) (carrier a k p) (showAt a k p j) x y

def useSide (z a b e t f g d k j v p x y h : Script) :=
  bin (bin (bin (bin (bin (bin (bin z a b) e t) f g) d k) j v) p x) y h

def outputBody (n : Nat) := lam (firstType n) fun l => lam (secondType n) fun m =>
  lam (storedType n) fun r =>
  withSections n lam fun a b e t f g d k j v p x y h =>
    let use := fun op => useSide op a b e t f g d k j v p x y h
    let c := carrier a k p
    let u := showAt a k p j
    let α := assemble a t h
    let z := store a k v d h
    let corner := sig c fun s => Inverses.agree a d α (app u s)
    let right := prod (Inverses.agree a g α (app u y)) corner
    let fields := prod (Inverses.agree a f α (app u x)) right
    pair (result a t f g d (sec a p) c u x y) α
      (pair fields (use l) (pair right (use m) (pair corner z (use r))))

def outputInputs (n : Nat) := arr (firstType n) (arr (secondType n) (arr (storedType n) (outputType n)))
theorem outputBodyTyped : Every .empty (outputBody 0).read (outputInputs 0).read :=
  verified (t := outputBody 0) (a := outputInputs 0) 80 (by unfold derivable; decide +kernel)


def output := app (bin (outputBody 0) first second) stored
theorem outputTyped : Every .empty output.read (outputType 0).read :=
  ((outputBodyTyped.app firstTyped).app secondTyped).app storedTyped
end Compose
end RSTT.FlatParameters.Derivation
