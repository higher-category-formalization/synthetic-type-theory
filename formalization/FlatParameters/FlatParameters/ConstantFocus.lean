import FlatParameters.ConstantActual

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

open Segment

def constantLine (a Z : Script) := lam a fun _ => Z
def through (n : Nat) (a m Z b l d k s q g : Script) :=
  follow n a m (constantLine a Z) b l d k q (app s b) g

def focusType (n : Nat) := preludeAt n piT fun a m Z b l d k e h c j s =>
  piT (access b (down a m) (start a m b l)) fun q =>
  piT (arr a (slice a m)) fun g =>
    let r := through n a m Z b l d k s q g
    arr (test a m Z b l d e h c j)
      (arr (required n a m Z b l d k e h s r)
      (arr (matching n a m Z b l d k e s r)
        (arr (select a m Z b l d k (lam a (app s))) (stationary a s))))
def focusBody (n : Nat) := lam (actualType n) fun H =>
  preludeAt n lam fun a m Z b l d k e h c j s =>
  lam (access b (down a m) (start a m b l)) fun q =>
  lam (arr a (slice a m)) fun g =>
    let y := bin (bin (bin (bin (bin (bin H a m) Z b) l d) k e) h c) j s
    app y (through n a m Z b l d k s q g)
def focusInputs (n : Nat) := arr (actualType n) (focusType n)
theorem focusBodyTyped : Every .empty (focusBody 0).read (focusInputs 0).read :=
  verified (t := focusBody 0) (a := focusInputs 0) 80 (by unfold derivable; decide +kernel)

def focus := app (focusBody 0) constancy
theorem focusTyped : Every .empty focus.read (focusType 0).read := focusBodyTyped.app actualTyped
end Constant
end RSTT.FlatParameters.Derivation
