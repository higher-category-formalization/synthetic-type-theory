import FlatParameters.InitialObjects

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Inverses
open Script Sorting

def data (a t e f d b z m : Script) := sig (draw a z m) fun r =>
  prod (atTop a b z m r) (prod (units a z m r) (turning a t e f d z m r))

def returnType (i : Nat) := shapes i piT fun a t c e f d h z =>
  arr (diagrams a t c e f d h z) (piT a fun b => piT (types i z) fun m =>
    arr (data a t e f d b z m) (uniqueInitial z m))

def returnBody (i : Nat) := lam (theoremType i) fun k =>
  shapes i lam fun a t c e f d h z =>
    lam (diagrams a t c e f d h z) fun test => lam a fun b => lam (types i z) fun m =>
    lam (data a t e f d b z m) fun y =>
      let n := bin (bin (bin (bin k a t) c e) f d) h z
      let u := bin (bin n test b) m (fst y)
      app (bin u (fst (snd y)) (fst (snd (snd y)))) (snd (snd (snd y)))
def returnInputs (i : Nat) := arr (theoremType i) (returnType i)
theorem returnBodyTyped : Every .empty (returnBody 0).read (returnInputs 0).read :=
  verified (t := returnBody 0) (a := returnInputs 0) 80 (by unfold derivable; decide +kernel)


def fromData := app (returnBody 0) proof
theorem fromDataTyped : Every .empty fromData.read (returnType 0).read :=
  returnBodyTyped.app proofTyped

end Inverses
end RSTT.FlatParameters.Derivation
