import FlatParameters.MarkedTrace
import FlatParameters.ReadIdentity

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def plain (a m f : Script) := lam a fun i => lam a fun j => lam (rel m i j) fun _ => app f i

def station (a v draw y : Script) := sig v fun j => Inverses.constant a (app draw j) y
def unitType (n : Nat) := journey n piT fun a m u b l d k q x g =>
  piT (based a u b x) (station a (vertical a m u b l d k x) (follow n a m u b l d k q x g))

def unitBody (n : Nat) := lam (constantType n) fun h =>
  journey n lam fun a m u b l d k q x g =>
    let z := based a u b x
    let v := vertical a m u b l d k x
    let r := follow n a m u b l d k q x g
    let aim := station a v r
    let j := bin (bin (bin h a u) b (down a m)) (start a m b l) q
    lam z fun y => split y (lam z aim) (lam (sections a u) fun f =>
      lam (path (app f b) x) fun p =>
        let t := pair v (plain a m f) p
        let b0 := app (bin j f x) p
        pair (aim (tag a u b x f p)) t (lam a fun i => app b0 (app g i)))
def unitInputs (n : Nat) := arr (constantType n) (unitType n)

theorem unitBodyTyped : Every .empty (unitBody 0).read (unitInputs 0).read :=
  verified (t := unitBody 0) (a := unitInputs 0) 80 (by unfold derivable; decide +kernel)


def unitProof := app (unitBody 0) constantProof
theorem unitTyped : Every .empty unitProof.read (unitType 0).read :=
  unitBodyTyped.app constantTyped

end Segment
end RSTT.FlatParameters.Derivation
