import FlatParameters.TraceLift

/-! Recurry an anchored diagram to an actual marked triangle. The intermediate statement keeps the reconstructed pair explicit. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

open Segment

def recurry (a m f : Script) := lam a fun i => lam a fun j => lam (rel m i j) fun p =>
  fst (bin f i (pt a m i j p))
def repack (a m f : Script) := lam a fun i => lam (Sorting.fiber a m i) fun w =>
  bin f i (pt a m i (fst w) (snd w))

def back (a m u b l d k x f : Script) :=
  pair (vertical a m u b l d k x) (recurry a m f) (Marked.witness b f (pt a m b b (app l b)))

def via (n : Nat) (a m u b l d k q x g f : Script) :=
  let v := vertical a m u b l d k x
  let r := follow n a m u b l d k q x g
  sig v fun t => hom a (app r t) (app (vtrace n a m u b x g) f)
def readType (n : Nat) := journey n piT fun a m u b l d k q x g =>
  piT (vtx n a m u b x) fun f => via n a m u b l d k q x g (repack a m f)
def readBody (n : Nat) := lam (Marked.forgetType n) fun h =>
  journey n lam fun a m u b l d k q x g =>
  lam (Marked.display n a u b x (down a m)) fun f =>
    let F := repack a m f
    let act := bin (bin (bin (bin h a u) b x) (down a m) (start a m b l)) q F
    pair (via n a m u b l d k q x g F) (back a m u b l d k x f)
      (lam a fun j => app act (app g j))

def readInputs (n : Nat) := arr (Marked.forgetType n) (readType n)
theorem readBodyTyped : Every .empty (readBody 0).read (readInputs 0).read :=
  verified (t := readBody 0) (a := readInputs 0) 80 (by unfold derivable; decide +kernel)


def readingBack := app (readBody 0) Marked.forget
theorem readingBackTyped : Every .empty readingBack.read (readType 0).read :=
  readBodyTyped.app Marked.forgetTyped
end Trace
end RSTT.FlatParameters.Derivation
