import FlatParameters.SliceProjection
import FlatParameters.StartCancel

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

open Promotion.FixedSide
def fixedAt (s p t r f : Script) := Promotion.FixedSide.fixed (boundary s p) t r f
def testAt (s p t r : Script) :=
  piT s fun f => arr (localAt s p t r f) (fixedAt s p t r f)
def backAt (s p t r : Script) :=
  piT s fun f => arr (fixedAt s p t r f) (localAt s p t r f)
def fixedType (n : Nat) := parameters n piT fun s _ p t r => testAt s p t r
def backType (n : Nat) := parameters n piT fun s _ p t r => backAt s p t r

def fixedBody (n : Nat) := lam (introType n) fun k => parameters n lam fun s a p t r =>
  let op := bin (bin (bin (bin k a s) s p) p t) r (property s p t r)
  app op (lam s fun f => idF (localAt s p t r f))
def backBody (n : Nat) := lam (elimType n) fun k => parameters n lam fun s a p t r =>
  let op := bin (bin (bin (bin k a s) s p) p t) r (lam s (fixedAt s p t r))
  app op (lam s fun f => idF (fixedAt s p t r f))
def fixedArgs (n : Nat) := arr (introType n) (fixedType n)
def backArgs (n : Nat) := arr (elimType n) (backType n)
theorem fixedBodyTyped : Every .empty (fixedBody 0).read (fixedArgs 0).read :=
  verified (t := fixedBody 0) (a := fixedArgs 0) 80 (by unfold derivable; decide +kernel)

theorem backBodyTyped : Every .empty (backBody 0).read (backArgs 0).read :=
  verified (t := backBody 0) (a := backArgs 0) 80 (by unfold derivable; decide +kernel)



def introOp := app (fixedBody 0) toFixed
def elimOp := app (backBody 0) fromFixed
theorem introTyped : Every .empty introOp.read (fixedType 0).read :=
  fixedBodyTyped.app toFixedTyped
theorem elimTyped : Every .empty elimOp.read (backType 0).read :=
  backBodyTyped.app fromFixedTyped
end Slice
end RSTT.FlatParameters.Derivation
