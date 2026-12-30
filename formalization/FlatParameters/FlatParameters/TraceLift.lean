import FlatParameters.TraceCover

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

open Segment

def vtx (n : Nat) (a m u b x : Script) :=
  carrier a (down a m) (Marked.span n a u b x)

def vtrace (n : Nat) (a m u b x g : Script) :=
  after a (vtx n a m u b x) (showAt a (down a m) (Marked.span n a u b x) g)
    (AnchoredSections.collect n a u b x)
def upType (n : Nat) := journey n piT fun a m u b l d k q x g =>
  covers a (vtx n a m u b x) (vtrace n a m u b x g)
    (vertical a m u b l d k x) (follow n a m u b l d k q x g)
def up (n : Nat) := journey n lam fun a m u b l d k q x g =>
  lam (vertical a m u b l d k x) fun v =>
    let t := values a m (fst v)
    let s := start a m b l
    let w := Marked.lift n a u b (down a m) s q t x (snd v)
    let last := follow n a m u b l d k q x g
    let target := sig (vtx n a m u b x) fun y =>
      hom a (app (vtrace n a m u b x g) y) (app last v)
    pair target w (lam a fun j => refl (bin last v j))
theorem upTyped : Every .empty (up 0).read (upType 0).read :=
  verified (t := up 0) (a := upType 0) 80 (by unfold derivable; decide +kernel)



end Trace
end RSTT.FlatParameters.Derivation
