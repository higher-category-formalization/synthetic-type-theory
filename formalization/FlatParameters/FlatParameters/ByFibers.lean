import FlatParameters.Graph

/-! Descent of equivalences along the total space of fibers. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def compareAll (a b c f g : Script) :=
  piT c fun z => equiv (fiberT a f z) (fiberT b g z)
def byFibersType (i : Nat) := piT (U i) fun a => piT (U i) fun b => piT (U i) fun c =>
  piT (arr a c) fun f => piT (arr b c) fun g =>
    arr (compareAll a b c f g) (equiv a b)

def byFibersInputs (i : Nat) := arr (graphType i)
  (arr (overType i) (arr (spanType i) (byFibersType i)))
def byFibers (i : Nat) := lam (graphType i) fun eq =>
  lam (overType i) fun tot => lam (spanType i) fun span =>
  lam (U i) fun a => lam (U i) fun b => lam (U i) fun c =>
  lam (arr a c) fun f => lam (arr b c) fun g =>
  lam (compareAll a b c f g) fun k =>
  let ef := app (app (app eq a) c) f
  let eg := app (app (app eq b) c) g
  let gf := graph a c f
  let gg := graph b c g
  let e := app (app (app (app tot c) (lam c (fiberT a f))) (lam c (fiberT b g))) k
  let d := app (app (app (app (app span b) gf) gg) eg) e
  app (app (app (app (app span a) b) gf) ef) d

theorem byFibersTyped :
    Every .empty (byFibers 0).read (byFibersInputs 0).read :=
  verified (t := byFibers 0) (a := byFibersInputs 0) 80 (by unfold derivable; decide +kernel)

def byFibersProof (i : Nat) :=
  evaluate (.two .app (shift i (byFibers 0).read) (graphProof i)) (overProof i) (spanBodyProof i)

theorem byFibersAt (Γ : Env) (i : Nat) : Judges Γ (byFibersProof i) (byFibersType i).read := by
  have t : Judges Γ (shift i (byFibers 0).read)
      ((graphType i).read.fn ((overType i).read.fn ((spanType i).read.fn
        (byFibersType i).read))) := byFibersTyped.closed i Γ
  exact ((t.applyFn (graphTyped Γ i)).applyFn (overTyped Γ i)).applyFn (spanBodyTyped Γ i)

end RSTT.FlatParameters.Derivation
