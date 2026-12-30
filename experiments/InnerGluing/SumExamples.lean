import FlatParameters.LimitTotal

/-! Independent unpacking of the rule in the original expression language. -/
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation TT.Form
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def sumRestriction := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun j =>
  all (U 0) fun t => all (arr b (arr t (U 0))) fun p =>
  let d := all b fun i => Form.sum t (app (app p i))
  let c := all a fun i => Form.sum t (app (app (compose a p j) i))
  arr (TT.restrictAt a b j t)
    (arr (all (arr b t) fun f =>
      let y := all b fun i => app (app p i) (app f i)
      let x := all a fun i => app (app (compose a p j) i) (app (compose a f j) i)
      isEquiv y x (lam y fun h => compose a h j))
    (isEquiv d c (lam d fun h => compose a h j)))

example (Γ : Env) : Judges Γ Limits.displayTotal (sumRestriction 0) := Limits.displayTotalTyped Γ

#print axioms RSTT.FlatParameters.Derivation.Limits.displayTotalTyped
#print axioms RSTT.FlatParameters.Derivation.Limits.totalTyped
