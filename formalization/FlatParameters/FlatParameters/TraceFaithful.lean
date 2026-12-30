import FlatParameters.TraceMap

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

def mappedType (n : Nat) := params n piT fun a b e t f g d z w c v r =>
  arr (faithful z c) (arr (comp a b e t f g d z v r)
    (comp a b e t f g d w v (after a v r c)))

def args (k a b e t f g d z w c v r : Script) :=
  bin (bin (bin (bin (bin (bin k a b) e t) f g) d z) w c) v r

def mappedBody (n : Nat) := lam (diagramType n) fun k =>
  params n lam fun a b e t f g d z _w c v r =>
    lam (faithful z c) fun i => lam (comp a b e t f g d z v r) fun h =>
    lam v fun x => lam v fun y =>
      let u := after a v r c
      lam (path (bin u x e) (bin u y b)) fun p =>
        let q := app (bin i (bin r x e) (bin r y b)) p
        let w := args k a b e t f g d z _w c v r
        app (bin w x y) (app (bin h x y) q)
def mappedInputs (n : Nat) := arr (diagramType n) (mappedType n)
theorem mappedBodyTyped : Every .empty (mappedBody 0).read (mappedInputs 0).read :=
  verified (t := mappedBody 0) (a := mappedInputs 0) 80 (by unfold derivable; decide +kernel)


def mapped := app (mappedBody 0) (diagram 0)
theorem mappedTyped : Every .empty mapped.read (mappedType 0).read := mappedBodyTyped.app diagramTyped
end Trace
end RSTT.FlatParameters.Derivation
