import FlatParameters.MarkedProjection
import FlatParameters.MarkedAccess

/-! Recover a product from its constant sections on the source zero
predicate. This argument uses no global point of that predicate. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow)
set_option maxRecDepth 28000
set_option maxHeartbeats 5100000

def gatePi := all (U 0) fun z => all (U 0) fun q => all (arrow q) fun d =>
  arr (all q fun x => gate z (app d x)) (gate z (rows q d))
def gatePiBody := lam GluingHorn.fe fun ext =>
  lam (U 0) fun z => lam (U 0) fun q => lam (arrow q) fun d =>
  lam (all q fun x => gate z (app d x)) fun g =>
    let a := rows q d
    let r := lam (arr z a) fun f => lam q fun x =>
      app (fst (app g x)) (lam z fun y => two f y x)
    let k := lam a fun f =>
      five ext q d (app r (const z f)) f
        (lam q fun x => app (snd (app g x)) (app f x))
    pair (gate z a) r k

theorem gatePiChecked : Every .empty (gatePiBody 0) (arr GluingHorn.fe gatePi 0) :=
  validate (by unfold accepts; decide +kernel)
def gatePiOp := Expr.two .app (gatePiBody 0) extProof.read
theorem gatePiReady : Every .empty gatePiOp (gatePi 0) := gatePiChecked.app GluingHorn.feTyped

def pred (t : Form) := arr (arrow t) (U 0)
def fixed (t r : Form) := all (U 0) fun z => all (arrow t) fun d =>
  arr (arr z (app r d)) (app r (lam t fun i => arr z (app d i)))
def gates (t r : Form) := all (U 0) fun z => all (arrow t) fun d =>
  arr (all t fun i => gate z (app d i)) (arr (arr z (app r d)) (app r d))
def gatesType := all (U 0) fun t => all (pred t) fun r =>
  arr (fixed t r) (arr (retracts t r) (gates t r))
def gatesTerm := lam (U 0) fun t => lam (pred t) fun r =>
  lam (fixed t r) fun power => lam (retracts t r) fun ret =>
  lam (U 0) fun z => lam (arrow t) fun d => lam (all t fun i => gate z (app d i)) fun g =>
  lam (arr z (app r d)) fun f =>
    let e := lam t fun i => arr z (app d i)
    let s := lam t fun i => lam (app d i) (const z)
    let k := lam t fun i => fst (app g i)
    let p := lam t fun i => snd (app g i)
    six ret e d s k p (three power z d f)

theorem gatesChecked : Every .empty (gatesTerm 0) (gatesType 0) :=
  validate (by unfold accepts; decide +kernel)
end RSTT.FlatParameters.Derivation.MarkedRows
