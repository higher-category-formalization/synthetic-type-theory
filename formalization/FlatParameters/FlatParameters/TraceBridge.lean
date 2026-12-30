import FlatParameters.TraceLower
import FlatParameters.TraceMove
import FlatParameters.AnchorEquivalence

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

open Segment

def edgesAt (n : Nat) (op : Script → (Script → Script) → Script) (a : Script)
    (w : Script → Script → Script → Script → Script → Script) :=
  op a fun e => op (U n) fun t => op (arr a t) fun f =>
    op (arr a t) fun j => op (arr a t) (w e t f j)
def source (n : Nat) (a m u b x g e t f j δ : Script) :=
  let p := Marked.span n a u b x
  comp a b e t f j δ (sec a p) (vtx n a m u b x) (showAt a (down a m) p g)
def dest (n : Nat) (a m u b l d k q x g e t f j δ : Script) :=
  comp a b e t f j δ (Segment.based a u b x) (vertical a m u b l d k x)
    (follow n a m u b l d k q x g)

def bridgeType (n : Nat) := journey n piT fun a m u b l d k q x g =>
  edgesAt n piT a fun e t f j δ =>
    arr (source n a m u b x g e t f j δ)
      (dest n a m u b l d k q x g e t f j δ)
def bridgeBody (n : Nat) := lam (moveType n) fun M =>
  lam (AnchoredSections.statement n) fun F =>
  lam (upType n) fun L => lam (lowerType n) fun R =>
  journey n lam fun a m u b l d k q x g =>
    edgesAt n lam a fun e t f j δ =>
      let p := Marked.span n a u b x
      let z := sec a p
      let w := Segment.based a u b x
      let c := AnchoredSections.collect n a u b x
      let r := showAt a (down a m) p g
      let β := args M a b e t f j δ z w c (vtx n a m u b x) r
      let α := bin β (vertical a m u b l d k x) (follow n a m u b l d k q x g)
      let use := fun v => run v a m u b l d k q x g
      bin (app α (bin (bin F a u) b x)) (use L) (use R)
def bridgeInputs (n : Nat) := arr (moveType n) (arr (AnchoredSections.statement n)
  (arr (upType n) (arr (lowerType n) (bridgeType n))))
theorem bridgeBodyTyped : Every .empty (bridgeBody 0).read (bridgeInputs 0).read :=
  verified (t := bridgeBody 0) (a := bridgeInputs 0) 80 (by unfold derivable; decide +kernel)


def bridge := bin (bin (bridgeBody 0) move AnchoredSections.proof) (up 0) lowerProof
theorem bridgeTyped : Every .empty bridge.read (bridgeType 0).read :=
  (((bridgeBodyTyped.app moveTyped).app AnchoredSections.ready).app upTyped).app lowerTyped
end Trace
end RSTT.FlatParameters.Derivation
