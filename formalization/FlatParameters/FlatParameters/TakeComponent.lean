import FlatParameters.SubtypeCriterion
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting


def omittedType (n : Nat) :=
  piT (U n) fun a => piT (U n) fun b => arr a (arr (isProp (prod a b)) (isProp b))

def omitted (n : Nat) := lam (U n) fun a => lam (U n) fun b =>
  let t := prod a b
  lam a fun x => lam (isProp t) fun k =>
    lam b fun u => lam b fun v => ap (asT (lam t snd) (arr t b))
      (bin k (pair t x u) (pair t x v))

theorem omittedTyped :
    Every .empty (omitted 0).read (omittedType 0).read :=
  verified (t := omitted 0) (a := omittedType 0) 80 (by unfold derivable; decide +kernel)

end Selection
end RSTT.FlatParameters.Derivation
