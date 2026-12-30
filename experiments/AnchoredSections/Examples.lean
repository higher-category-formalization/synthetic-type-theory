import FlatParameters.AnchorEquivalence

namespace RSTT.FlatParameters.Derivation.AnchorTests
open TT Script
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-- Write out the map directly so that both examples check which marking is used. -/
def test (n : Nat) (body : Script → Script → Script → Script) :=
  piT (U n) fun a => piT (arr a (U n)) fun u => piT a fun b =>
  piT (app u b) fun x =>
    let t := piT a (Limits.anchored n a u b x)
    let c := lam t fun s =>
      Segment.tag a u b x (lam a fun i => fst (app s i)) (app (snd (app s b)) (refl b))
    body t (Segment.based a u b x) c

def reflection (n : Nat) :=
  test n fun t _ c => piT t fun s => piT t fun w => arr (path (app c s) (app c w)) (path s w)

example (Γ : Env) (n : Nat) :
    Judges Γ (shift n AnchoredSections.proof.read) (reflection n).read :=
  AnchoredSections.result Γ n

example (Γ : Env) (n : Nat) :
    Judges Γ (AnchoredSections.equivalence n) (test n eqv).read :=
  AnchoredSections.isEquiv Γ n

end RSTT.FlatParameters.Derivation.AnchorTests
