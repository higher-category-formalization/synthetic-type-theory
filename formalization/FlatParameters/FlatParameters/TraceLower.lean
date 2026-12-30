import FlatParameters.TraceRepack

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

open Segment

def lowerType (n : Nat) := journey n piT fun a m u b l d k q x g =>
  covers a (vertical a m u b l d k x) (follow n a m u b l d k q x g)
    (vtx n a m u b x) (vtrace n a m u b x g)
def lowerBody (n : Nat) := lam (Trace.readType n) fun w => lam (repType n) fun p =>
  journey n lam fun a m u b l d k q x g =>
    let c := vtx n a m u b x
    lam c fun f =>
      let h := bin (bin p a m) (Marked.span n a u b x) f
      let r := app (run w a m u b l d k q x g) f
      transport n c (lam c (via n a m u b l d k q x g)) (repack a m f) r f h
def lowerInputs (n : Nat) := arr (Trace.readType n) (arr (repType n) (lowerType n))
theorem lowerBodyTyped : Every .empty (lowerBody 0).read (lowerInputs 0).read :=
  verified (t := lowerBody 0) (a := lowerInputs 0) 80 (by unfold derivable; decide +kernel)


def lowerProof := bin (lowerBody 0) readingBack rep
theorem lowerTyped : Every .empty lowerProof.read (lowerType 0).read :=
  (lowerBodyTyped.app readingBackTyped).app repTyped
end Trace
end RSTT.FlatParameters.Derivation
