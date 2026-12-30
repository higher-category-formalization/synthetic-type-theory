import FlatParameters.BiImplication
import FlatParameters.RecoverLocal

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def allCenters (x p : Script) := piT x fun v => contr (app p v)
def proofType (i : Nat) := piT (U i) fun x => piT (arr x (U i)) fun p => isProp (allCenters x p)
def proofBody (i : Nat) := lam (extType i) fun ext => lam (contractPropType i) fun uniq =>
  lam (U i) fun x => lam (arr x (U i)) fun p =>
    let e := allCenters x p
    lam e fun f => lam e fun g =>
      let k := bin ext x (lam x fun v => contr (app p v))
      app (bin k f g) (lam x fun v => bin (app uniq (app p v)) (app f v) (app g v))
def proofInputs (i : Nat) := arr (extType i) (arr (contractPropType i) (proofType i))

def criterionType (i : Nat) := Selection.parameters i piT fun s a p t r =>
  piT a fun x => piT (fiberT s p x) fun v =>
    equiv (Selection.localAt s p t r (fst v)) (initial i s a p t r x v)

def criterionBody (i : Nat) := lam (localType i) fun f => lam (converseType i) fun g =>
  lam (Selection.localType i) fun l => lam (proofType i) fun u => lam (bothType i) fun k =>
  Selection.parameters i lam fun s a p t r =>
    lam a fun x => lam (fiberT s p x) fun v =>
      let h := fun z => bin (act z s a p t r) x v
      let d := fiberT s p x
      let b := bin u d (lam d (edges i s a p t r x v))
      let z := app (act l s a p t r) (fst v)
      let m := bin k (Selection.localAt s p t r (fst v)) (initial i s a p t r x v)
      bin (bin m (h f) (h g)) z b

def criterionInputs (i : Nat) := arr (localType i) (arr (converseType i)
  (arr (Selection.localType i) (arr (proofType i) (arr (bothType i) (criterionType i)))))

theorem proofBodyTyped : Every .empty (proofBody 0).read (proofInputs 0).read :=
  verified (t := proofBody 0) (a := proofInputs 0) 80 (by unfold derivable; decide +kernel)

theorem criterionBodyTyped : Every .empty (criterionBody 0).read (criterionInputs 0).read :=
  verified (t := criterionBody 0) (a := criterionInputs 0) 80 (by unfold derivable; decide +kernel)


def proof := bin (proofBody 0) extProof contractProof
theorem proofTyped : Every .empty proof.read (proofType 0).read :=
  (proofBodyTyped.app funext).app contractTyped

def before := bin (bin (criterionBody 0) localProof converseProof) Selection.localProof proof
theorem beforeTyped : Every .empty before.read (arr (bothType 0) (criterionType 0)).read :=
  (((criterionBodyTyped.app localTyped).app converseTyped).app Selection.localProofTyped).app proofTyped

def criterion (i : Nat) := Expr.two .app (shift i before.read) (both i)
theorem criterionTyped (Γ : Env) (i : Nat) :
    Judges Γ (criterion i) (criterionType i).read := by
  have k : Judges Γ (shift i before.read) ((bothType i).read.fn (criterionType i).read) :=
    beforeTyped.closed i Γ
  exact k.applyFn (bothTyped Γ i)

end Vertical
end RSTT.FlatParameters.Derivation
