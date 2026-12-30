import FlatParameters.GlueLiftGateLocal

/-! Descend a value specified at k(0) = 0 to a value specified at
k(i) = 0. The output includes its comparison with every original
value. Only the upper unary test on a clipped line is used. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction Horn
open GluingHorn (op symmetric set twoBounds boundType simple meet)
set_option maxRecDepth 24000
set_option maxHeartbeats 4100000

def input (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind i fun e => bind (op i) fun m =>
  bind (set i) fun s => bind (lowerBound i b m) fun v =>
  bind (all i fun j => ord m j e) fun c => bind (symmetric i m) fun h =>
  bind (GluingHorn.LocalCut.endpoints i e m) fun l =>
  bind (arr i i) (body i b e m s v c h l)

def accessType := input all fun i b _ m _ _ _ _ _ k =>
  access i b (zeros i b k) (lam (U 0) (simple i m))
def accessBody := lam boundType fun low => lam fromLocal fun ret =>
  input lam fun i b e m s v c h l k =>
  lam i fun j => lam (U 0) fun d => lam (simple i m d) fun a =>
    let z := eq (app k b) b
    let w := eq (app k j) b
    let f := lam i fun t => app k (two m j t)
    let r := twoBounds m b (app f b) (app f e)
    let p := chain 0 i (app f b) (app k (two m b j)) (app k b) (ap k (two h j b)) (ap k (app v j))
    let t := back 0 i (app f b) (app k b) p
    let step := lam w fun x => lam r fun y =>
      let q := chain 0 i (app f e) (app k j) b (ap k (app c j)) x
      let d0 := four (five low i b m v h) (app f b) (app f e) (snd y) q
      chain 0 i (app k b) (app f b) b t d0
    let loc := four l f b d a
    app (six ret z w d r (two s (app k b) b) loc) step

def accessArgs := arr boundType (arr fromLocal accessType)
theorem accessChecked : Every .empty (accessBody 0) (accessArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def atInterval := evaluate (evaluate (evaluate (evaluate (evaluate (accessBody 0)
    (GluingHorn.bound 0) factorOp) (I 0) (lo 0))
    (hi 0) (meet 0)) (.basic .intervalSet) (.basic .botLe)) (.basic .leTop) (.basic .meetComm)
def accessRule := all (arr I I) fun k => access I lo (zeros I lo k) GluingHorn.simpleCode

theorem accessTyped (Γ : Env) : Judges Γ atInterval
    (arr GluingHorn.LocalCut.localUnary accessRule 0) := by
  have a : Judges Γ (evaluate (accessBody 0) (GluingHorn.bound 0) factorOp)
      (accessType 0) :=
    ((accessChecked.app GluingHorn.boundChecked).app factorReady).closed 0 Γ
  have b := ((a.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have c := ((b.app (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)
  exact (c.app (.basic .leTop)).app (.basic .meetComm)

end RSTT.FlatParameters.Derivation.GlueLift
