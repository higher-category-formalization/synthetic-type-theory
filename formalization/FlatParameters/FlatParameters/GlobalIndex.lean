import FlatParameters.GlobalEquivalence

/-! An edge satisfies the global test if it passes on every extension of its line, along every path identifying the two lines. A repeated line tests the converse. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace GlobalChoice
open Script Sorting
open SmallPower (apply5 thick)

def over (_b s c r : Script) := piT c fun z => arr (app s (app r z)) (U 0)
def atBase (s c r t : Script) := piT c fun z =>
  unique (app s (app r z)) (app t z)
def along (s p c r t : Script) := piT c fun z =>
  implies (app s (app r z)) (app p (app r z)) (app t z)
def backAt (b s p r t d : Script) := piT b fun u =>
  let z := app d u
  implies (app s (app r z)) (app t z) (app p (app r z))

def index (bind : Script → (Script → Script) → Script)
    (act : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U 1) fun b => bind (arr b (U 0)) fun s => bind (bySide b s 0) fun p =>
    bind (U 1) fun c => bind (arr c b) fun r =>
    bind (over b s c r) (act b s p c r)
def onExtension (b s r t u f z e : Script) :=
  app (app t z) (transport 0 b s u f (app r z) e)
def globalAt (b s c r t u f : Script) := piT c fun z =>
  piT (path u (app r z)) (onExtension b s r t u f z)
def globalTest (b s c r t : Script) := lam b fun u =>
  lam (app s u) (globalAt b s c r t u)
def testPropType := index piT fun b s _ c r t =>
  arr (atBase s c r t) (mere b s (globalTest b s c r t))
def propArgs := arr (propPi 1 0) (arr (propPi 1 1) testPropType)
def propBody := lam (propPi 1 0) fun lower => lam (propPi 1 1) fun keep =>
  index lam fun b s _ c r t => lam (atBase s c r t) fun h =>
  lam b fun u => lam (app s u) fun f =>
    let e := fun z => path u (app r z)
    let q := onExtension b s r t u f
    app (bin keep c (lam c fun z => piT (e z) (q z)))
      (lam c fun z => app (bin lower (e z) (lam (e z) (q z)))
        (lam (e z) fun v => bin h z (transport 0 b s u f (app r z) v)))

def moveOn (b s p u f v e : Script) := bin p v (transport 0 b s u f v e)
def pushType := index piT fun b s p c r t =>
  arr (along s p c r t) (consequence b s p (globalTest b s c r t))
def pushBody := index lam fun b s p c r t => lam (along s p c r t) fun h =>
  lam b fun u => lam (app s u) fun f => lam (bin p u f) fun l =>
  lam c fun z => lam (path u (app r z)) fun e =>
    let g := transport 0 b s u f (app r z) e
    let M := lam b fun v => lam (path u v) (moveOn b s p u f v)
    app (bin h z g) (elim 0 b u M l (app r z) e)

def returns (b r d : Script) := piT b fun u => path u (app r (app d u))
def pullType := index piT fun b s p c r t => piT (arr b c) fun d =>
  arr (returns b r d) (arr (backAt b s p r t d)
    (consequence b s (globalTest b s c r t) p))
def pullBody := index lam fun b s p c r t => lam (arr b c) fun d =>
  lam (returns b r d) fun re => lam (backAt b s p r t d) fun h =>
  lam b fun u => lam (app s u) fun f => lam (globalAt b s c r t u f) fun q =>
    let z := app d u
    let e := app re u
    let g := transport 0 b s u f (app r z) e
    let M := lam b fun v => lam (path u v) fun a => arr (moveOn b s p u f v a) (bin p u f)
    app (elim 0 b u M (idF (bin p u f)) (app r z) e)
      (app (bin h u g) (bin q z e))

theorem propBodyChecked : Every .empty propBody.read propArgs.read :=
  verified (t:=propBody) (a:=propArgs) 80 (by unfold derivable; decide +kernel)
theorem pushBodyChecked : Every .empty pushBody.read pushType.read :=
  verified (t:=pushBody) (a:=pushType) 80 (by unfold derivable; decide +kernel)
theorem pullBodyChecked : Every .empty pullBody.read pullType.read :=
  verified (t:=pullBody) (a:=pullType) 80 (by unfold derivable; decide +kernel)

def testProp := evaluate propBody.read lower (keep 1)
theorem testPropTyped (Γ : Env) : Judges Γ testProp testPropType.read :=
  ((propBodyChecked.closed 0 Γ).app (lowerTyped Γ)).app (keepTyped Γ 1)

end GlobalChoice
end RSTT.FlatParameters.Derivation
