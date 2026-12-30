import FlatParameters.PairAll

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def coneType (n : Nat) := baseAt n all fun x a i u => contr (bundle x a i u)
def uncurry (n : Nat) := baseAt n all fun x a i u =>
  all (total x a) (overPair x a i u)
theorem reduceOutput (n : Nat) : Conv (allCodes n 0) (uncurry n 0) := by
  iterate 5 apply Conv.bind (.refl _)
  exact .beta
theorem uncurry0 : Every .empty (uncurry 0 0) (.univ 1) := validate (by unfold accepts; decide +kernel)
theorem uncurry1 : Every .empty (uncurry 1 0) (.univ 2) := validate (by unfold accepts; decide +kernel)
def coneBody (n : Nat) := lam (uncurry n) fun h => lam (collapses n) fun k =>
  baseAt n lam fun x a i u =>
    four k (total x a) (motive x a i u) (center x a i u) (four h x a i u)
def coneArgs (n : Nat) := arr (uncurry n) (arr (collapses n) (coneType n))
theorem coneBodyTyped0 : Every .empty (coneBody 0 0) (coneArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem coneBodyTyped1 : Every .empty (coneBody 1 0) (coneArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)



def coneStep (n : Nat) := Expr.two .app (coneBody n 0) (allSteps n)
def cone (n : Nat) := Expr.two .app (shift 0 (coneStep n)) (shift n collapse)
theorem coneStep0 : Every .empty (coneStep 0) (arr (collapses 0) (coneType 0) 0) :=
  coneBodyTyped0.app (allSteps0.conv uncurry0 (reduceOutput 0))
theorem coneStep1 : Every .empty (coneStep 1) (arr (collapses 1) (coneType 1) 0) :=
  coneBodyTyped1.app (allSteps1.conv uncurry1 (reduceOutput 1))
theorem coneTyped0 (Γ : Env) : Judges Γ (cone 0) (coneType 0 0) := by
  have k : Judges Γ (shift 0 (coneStep 0)) ((collapses 0 0).fn (coneType 0 0)) := coneStep0.closed 0 Γ
  exact k.applyFn (collapseTyped.closed 0 Γ)
theorem coneTyped1 (Γ : Env) : Judges Γ (cone 1) (coneType 1 0) := by
  have k : Judges Γ (shift 0 (coneStep 1)) ((collapses 1 0).fn (coneType 1 0)) := coneStep1.closed 0 Γ
  exact k.applyFn (collapseTyped.closed 1 Γ)
end RSTT.FlatParameters.Derivation.PairPaths
