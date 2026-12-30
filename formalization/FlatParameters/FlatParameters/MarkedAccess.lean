import FlatParameters.GlueLiftAccess

/-! Local unary comparison gives a retraction on constant data,
including the case where the lower zero proposition is uninhabited
in the current context. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction Horn
open GluingHorn (twoBounds boundType simple meet)
set_option maxRecDepth 24000
set_option maxHeartbeats 4100000

def gate (z d : Form) := Form.sum (arr (arr z d) d) fun r =>
  all d fun x => eq (app r (const z x)) x
def gateRule := all (arr I I) fun k => all I fun j => arr (eq (app k j) lo)
  (all (U 0) fun d => arr (TT.simplicial d) (gate (eq (app k lo) lo) d))

def useGate := all (U 0) fun z => all (U 0) fun d => all (U 0) fun r =>
  arr (TT.localAt r d) (arr (arr r z) (gate z d))
def useGateTerm := lam GluingHorn.recoverType fun ret =>
  lam (U 0) fun z => lam (U 0) fun d => lam (U 0) fun r =>
  lam (TT.localAt r d) fun loc => lam (arr r z) fun u =>
    let read := lam (arr z d) fun f => GluingHorn.chosen loc (lam r fun i => app f (app u i))
    let unit := lam d fun x => six ret r d loc (const r x) x (const r (refl x))
    pair (gate z d) read unit
theorem useGateChecked : Every .empty (useGateTerm 0) (arr GluingHorn.recoverType useGate 0) :=
  validate (by unfold accepts; decide +kernel)
def useGateOp := Expr.two .app (useGateTerm 0) GluingHorn.recoverOp
theorem useGateReady : Every .empty useGateOp (useGate 0) :=
  useGateChecked.app GluingHorn.recoverTyped

def gateTest := GlueLift.input all fun i b _ m _ _ _ _ _ k =>
  all i fun j => arr (eq (app k j) b) (all (U 0) fun d =>
    arr (simple i m d) (gate (eq (app k b) b) d))
def gateTerm := lam boundType fun low => lam useGate fun ret =>
  GlueLift.input lam fun i b e m _ v c h l k =>
  lam i fun j => lam (eq (app k j) b) fun x =>
  lam (U 0) fun d => lam (simple i m d) fun a =>
    let z := eq (app k b) b
    let f := lam i fun t => app k (two m j t)
    let r := twoBounds m b (app f b) (app f e)
    let p := chain 0 i (app f b) (app k (two m b j)) (app k b) (ap k (two h j b)) (ap k (app v j))
    let t := back 0 i (app f b) (app k b) p
    let step := lam r fun y =>
      let q := chain 0 i (app f e) (app k j) b (ap k (app c j)) x
      let d0 := four (five low i b m v h) (app f b) (app f e) (snd y) q
      chain 0 i (app k b) (app f b) b t d0
    five ret z d r (four l f b d a) step
def gateArgs := arr boundType (arr useGate gateTest)
theorem gateChecked : Every .empty (gateTerm 0) (gateArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def gateOp := evaluate (evaluate (evaluate (evaluate (evaluate (gateTerm 0)
    (GluingHorn.bound 0) useGateOp) (I 0) (lo 0))
    (hi 0) (meet 0)) (.basic .intervalSet) (.basic .botLe)) (.basic .leTop) (.basic .meetComm)
theorem gateTyped (Γ : Env) : Judges Γ gateOp (arr GluingHorn.LocalCut.localUnary gateRule 0) := by
  have a : Judges Γ (evaluate (gateTerm 0) (GluingHorn.bound 0) useGateOp) (gateTest 0) :=
    ((gateChecked.app GluingHorn.boundChecked).app useGateReady).closed 0 Γ
  have b := ((a.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have c := ((b.app (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)
  exact (c.app (.basic .leTop)).app (.basic .meetComm)

end RSTT.FlatParameters.Derivation.MarkedRows
