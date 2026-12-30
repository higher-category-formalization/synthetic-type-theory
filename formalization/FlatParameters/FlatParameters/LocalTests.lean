import FlatParameters.LocalTest
import FlatParameters.LocalGluing

/-! Instantiate the two point tests using projection gluing. The
simpliciality test uses the indicated test type at each pair of
interval points. No inhabitant of that type is required. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

def closing (test : Script → Script) :=
  piT (U 0) fun c => piT (arr c (U 0)) fun p => piT (U 0) fun d =>
    arr (test c) (arr (piT c fun y => test (app p y)) (test (gl c p d)))

def across (i b a : Script) :=
  piT i fun u => piT i fun v => localType (bin b u v) a

def varySpec := piT (U 0) fun i =>
  piT (arr i (arr i (U 0))) fun b => closing (across i b)

def varyBody := lam glSpec fun clos =>
  lam (U 0) fun i => lam (arr i (arr i (U 0))) fun b =>
  lam (U 0) fun c => lam (arr c (U 0)) fun p => lam (U 0) fun d =>
  lam (across i b c) fun h => lam (piT c fun y => across i b (app p y)) fun k =>
  lam i fun u => lam i fun v =>
    bin (bin (bin clos (bin b u v) c) p d) (bin h u v)
      (lam c fun x => bin (app k x) u v)

theorem varyChecked : Every .empty varyBody.read (arr glSpec varySpec).read :=
  verified (t := varyBody) (a := arr glSpec varySpec) 95 (by unfold derivable; decide +kernel)

def varies := Expr.two .app (shift 0 varyBody.read) glProof

theorem variesTyped (Γ : Env) : Judges Γ varies varySpec.read := by
  have e : Judges Γ (shift 0 varyBody.read) (glSpec.read.fn varySpec.read) :=
    varyChecked.closed 0 Γ
  exact e.applyFn (glTyped Γ)

def fixed := Expr.two .app glProof (TT.walking 0)
def varying :=
  evaluate varies (.basic .interval) (SubtypeTest.domain 0)

def fixedGoal := (closing (localType (fun _ => embed (TT.walking 0)))).read
def varyingGoal := (closing (across (fun _ => .basic .interval)
    (fun _ => embed (SubtypeTest.domain 0)))).read

theorem fixedTyped (Γ : Env) : Judges Γ fixed fixedGoal :=
  (glTyped Γ).app (closed TT.walking_typed Γ)

theorem varyingTyped (Γ : Env) : Judges Γ varying varyingGoal := by
  have h : Judges Γ (SubtypeTest.domain 0)
      (Expr.fn (.basic .interval) (.fn (.basic .interval) (.univ 0))) :=
    closed (TT.checked 50 rfl) Γ
  exact ((variesTyped Γ).app (.basic .interval)).app h

theorem fixedBeta : Conv fixedGoal (Directed.law Categories.rezk) :=
  ((conversion _ _ 95).get (by decide +kernel)).down

theorem varyingBeta : Conv varyingGoal (Directed.law Categories.simplicial) :=
  ((conversion _ _ 95).get (by decide +kernel)).down

theorem rezkClosure (Γ : Env) : Judges Γ fixed (Directed.law Categories.rezk) :=
  (fixedTyped Γ).conv (Directed.lawTyped (Categories.rezkTyped Γ)) fixedBeta

theorem simplicialClosure (Γ : Env) : Judges Γ varying (Directed.law Categories.simplicial) :=
  (varyingTyped Γ).conv (Directed.lawTyped (Categories.simplicialTyped Γ)) varyingBeta

end RSTT.FlatParameters.Derivation.LocalFamilies
