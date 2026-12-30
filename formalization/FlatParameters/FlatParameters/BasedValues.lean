import FlatParameters.LimitLiteral

/-! Anchor a family at b : I and x : A(b) by storing, for every proof of b=i, a path to the transported point. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def points (n : Nat) (a u b x i : Script) :=
  lam (path b i) fun q => Derivation.transport n a u b x i q
def anchored (n : Nat) (a u b x i : Script) :=
  constrained (app u i) (path b i) (points n a u b x i)
def data (n : Nat) (r : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  r (U n) fun a => r (arr a (U n)) fun u =>
  r a fun b => r (app u b) fun x => r a (k a u b x)
def targetsType (n : Nat) := data n piT fun _ u b _ i =>
  arr (path b i) (app u i)
def targets (n : Nat) := data n lam (points n)
def family (n : Nat) := data n lam (anchored n)
def familyType (n : Nat) := data n piT fun _ _ _ _ _ => U n
theorem targetsTyped : Every .empty (targets 0).read (targetsType 0).read :=
  verified (t := targets 0) (a := targetsType 0) 80 (by unfold derivable; decide +kernel)

theorem familyTyped : Every .empty (family 0).read (familyType 0).read :=
  verified (t := family 0) (a := familyType 0) 80 (by unfold derivable; decide +kernel)



end Limits
end RSTT.FlatParameters.Derivation
