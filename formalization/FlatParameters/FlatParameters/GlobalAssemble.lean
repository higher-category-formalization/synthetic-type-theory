import FlatParameters.GlobalIndex

/-! Equivalence of the two types of selections, indexed by a possibly large type of lines and by all paths from a line to a first side. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace GlobalChoice
open Script Sorting
open SmallPower (apply5 thick)

def outcome (b s a k p c r t : Script) :=
  piT (arr b c) fun d => arr (returns b r d) (arr (backAt b s p r t d)
    (arr (mere b s p) (arr (atBase s c r t)
    (arr (arr (choices b s a k p) (along s p c r t))
      (equiv (choices b s a k p) (choices b s a k (globalTest b s c r t)))))))
def criterion := index piT fun b s p c r t =>
  piT (arr b (U 0)) fun a => piT (evaluation b s a) fun k => outcome b s a k p c r t

def criterionArgs := arr aim (arr testPropType (arr pushType (arr pullType criterion)))
def criterionBody := lam aim fun compare => lam testPropType fun test =>
  lam pushType fun out => lam pullType fun into =>
  index lam fun b s p c r t => lam (arr b (U 0)) fun a => lam (evaluation b s a) fun k =>
  lam (arr b c) fun d => lam (returns b r d) fun e =>
  lam (backAt b s p r t d) fun repeatAt =>
  lam (mere b s p) fun hp => lam (atBase s c r t) fun ht =>
  lam (arr (choices b s a k p) (along s p c r t)) fun promote =>
    let build := fun f => bin (bin (bin f b s) p c) r t
    let f := lam (choices b s a k p) fun w => app (build out) (app promote w)
    let g := app (bin (build into) d e) repeatAt
    let q := globalTest b s c r t
    let op := bin (bin (bin compare b s) a k) p q
    bin (bin op hp (app (build test) ht)) f g

theorem criterionBodyChecked : Every .empty criterionBody.read criterionArgs.read :=
  verified (t:=criterionBody) (a:=criterionArgs) 80 (by unfold derivable; decide +kernel)

def assembleAt := evaluate (evaluate criterionBody.read comparison testProp)
  pushBody.read pullBody.read
theorem criterionTyped (Γ : Env) : Judges Γ assembleAt criterion.read := by
  have f := ((criterionBodyChecked.closed 0 Γ).app (comparisonTyped Γ)).app (testPropTyped Γ)
  exact (f.app (pushBodyChecked.closed 0 Γ)).app (pullBodyChecked.closed 0 Γ)

end GlobalChoice
end RSTT.FlatParameters.Derivation
