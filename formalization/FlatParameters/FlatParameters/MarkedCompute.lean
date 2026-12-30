import FlatParameters.MarkedAction

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Marked
open Script Sorting Segment

def collectAt (n : Nat) (a u b k l q t x r w : Script) :=
  let f := lift n a u b k l q t x r
  app (AnchoredSections.collect n a u b x) (sample a f w)

def agreementType (n : Nat) := frame n piT fun a u b k l q t x r =>
  piT (Segment.sections a k) fun w =>
    path (collectAt n a u b k l q t x r w) (Segment.read n a u b t l x r q w)
def agreement (n : Nat) := frame n lam fun a u b k l q t x r =>
  lam (Segment.sections a k) fun w => refl (Segment.read n a u b t l x r q w)
theorem agreementTyped : Every .empty (agreement 0).read (agreementType 0).read :=
  verified (t := agreement 0) (a := agreementType 0) 80 (by unfold derivable; decide +kernel)



end Marked
end RSTT.FlatParameters.Derivation
