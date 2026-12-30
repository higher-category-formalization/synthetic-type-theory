import FlatParameters.SectionsTotal
import FlatParameters.AnchoredSections
import FlatParameters.QinvRule

/-! Combining a retraction with specified preimages. This form
permits the first component of a pair to change by eta. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT
open Script Sorting
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def retracts (a f g : Script) := piT a fun x => path (app g (app f x)) x
def hits (a b f : Script) := piT b (fiberT a f)
def criterionType (n : Nat) := piT (U n) fun a => piT (U n) fun b =>
  piT (arr a b) fun f => piT (arr b a) fun g =>
    arr (retracts a f g) (arr (hits a b f) (eqv a b f))
def criterion := lam (qinvType 0) fun q => lam (AnchoredSections.pullbackType 0) fun k =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f => lam (arr b a) fun g =>
    lam (retracts a f g) fun l => lam (hits a b f) fun p =>
      let i := lam b fun x => fst (app p x)
      let inj := app (bin (bin k a b) f g) l
      let h := lam a fun x => app (bin inj (app i (app f x)) x) (snd (app p (app f x)))
      let c := lam b fun y => snd (app p y)
      bin (bin (bin q a b) f i) h c
def critArgs := arr (qinvType 0) (arr (AnchoredSections.pullbackType 0) (criterionType 0))
theorem criterionChecked : Every .empty criterion.read critArgs.read :=
  verified (t := criterion) (a := critArgs) 90 (by unfold derivable; decide +kernel)
def criterionOp := evaluate criterion.read (qinvRule 0).read (AnchoredSections.pullback 0).read
theorem criterionTyped (Γ : Env) : Judges Γ criterionOp (criterionType 0).read := by
  have k : Judges Γ criterion.read critArgs.read := criterionChecked.closed 0 Γ
  have q : Judges Γ (AnchoredSections.pullback 0).read (AnchoredSections.pullbackType 0).read :=
    AnchoredSections.pullbackChecked.closed 0 Γ
  exact (k.app (qinv Γ 0)).app q

end RSTT.FlatParameters.Derivation.Matching
