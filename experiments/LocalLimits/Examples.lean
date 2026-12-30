import FlatParameters.LimitPi
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

variable {Γ : Env}

example : Judges Γ Limits.onPaths
    ((all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
      all (U 0) fun t => arr (TT.restrictAt a b j t) (all (arr b t) fun f =>
      all (arr b t) fun g =>
        isEquiv (all b fun i => eq (app f i) (app g i))
          (all a fun i => eq (app (compose a f j) i) (app (compose a g j) i))
          (lam (all b fun i => eq (app f i) (app g i)) fun h => compose a h j))) 0) :=
  Limits.pathsTyped Γ

def statement := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (U 0) fun t => all (arr t (U 0)) fun p =>
  arr (TT.restrictAt a b j t)
    (arr (all (arr b t) fun f =>
      let d := all b fun i => app p (app f i)
      isEquiv d (all a fun i => app p (app (compose a f j) i)) (lam d fun h => compose a h j))
    (TT.restrictAt a b j (Form.sum t (app p))))

example : Judges Γ Limits.total (statement 0) := Limits.totalTyped Γ
example : Judges Γ Limits.combine (Limits.prodType 0).read := Limits.combineTyped Γ

#print axioms RSTT.FlatParameters.Derivation.Limits.totalTyped
#print axioms RSTT.FlatParameters.Derivation.Limits.pathsTyped
#print axioms RSTT.FlatParameters.Derivation.Limits.combineTyped
