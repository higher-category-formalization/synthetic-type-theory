import FlatParameters.PowerNaturality

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Transpose TotalContraction


open PowerTransfer (strong allDims)
open RelativeGluing (Map)
def tested (m : Nat) (x a b f : Expr) :=
  strong m (Display.total x a) (Display.total x b) (projection x a b f)

theorem step {Γ : Env} {x a b f t : Expr} {n : Nat} (hn : n ≤ 1) (m : Nat)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map x a b))
    (ht : Judges Γ t (tested m x.power (lines x a) (lines x b) (send x a f))) :
    ∃ z, Judges Γ z (tested (m+1) x a b f) := by
  have l := linesTyped hx ha
  have r := linesTyped hx hb
  have q := sendTyped hx ha hb hf
  obtain ⟨_,v⟩ := compatibleTyped hn hx.fromLock ha.fromLock
  obtain ⟨_,w⟩ := compatibleTyped hn hx.fromLock hb.fromLock
  exact allDims m (n:=max n 0) (by omega) (square x a b f)
    (Display.totalTyped hx ha).power (Display.totalTyped hx hb).power
    (Display.totalTyped hx.power l) (Display.totalTyped hx.power r)
    (powerAction (Display.totalTyped hx ha) (projectionTyped hx ha hb hf))
    (projectionTyped hx.power l r q) (comparisonTyped hx ha) (comparisonTyped hx hb)
    v w ht

end PowerSplit
end RSTT.FlatParameters.Derivation
