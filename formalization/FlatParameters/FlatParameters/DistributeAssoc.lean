import FlatParameters.Distribute

/-! Two reindexings of nested dependent sums. The equivalences
compute by dependent elimination on pairs. -/
namespace RSTT.FlatParameters.Derivation.Distribute
open TT
set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

namespace Nest
open Script
def times (x a : Script) := sig x (app a)
def outer (x a d : Script) := sig (times x a) (app d)
def row (x a d i : Script) := sig (app a i) fun u => app d (pair (times x a) i u)
def inner (x a d : Script) := sig x (row x a d)
def to (x a d : Script) := lam (outer x a d) fun z =>
  let t := times x a
  let s := inner x a d
  let c := lam t fun w => arr (app d w) s
  let f := lam x fun i => lam (app a i) fun u => lam (app d (pair t i u)) fun v =>
    pair s i (pair (row x a d i) u v)
  app (split (fst z) c f) (snd z)

def fromPair (x a d : Script) := lam (inner x a d) fun z =>
  pair (outer x a d) (pair (times x a) (fst z) (fst (snd z))) (snd (snd z))

def assocRule := piT (U 0) fun x => piT (arr x (U 0)) fun a =>
  piT (arr (times x a) (U 0)) fun d => path (outer x a d) (inner x a d)

def assocBody := lam (qinvType 0) fun qi =>
  lam (U 0) fun x => lam (arr x (U 0)) fun a => lam (arr (times x a) (U 0)) fun d =>
    let t := times x a
    let u := outer x a d
    let v := inner x a d
    let f := to x a d
    let g := fromPair x a d
    let l := lam u fun z => path (app g (app f z)) z
    let r := lam v fun z => path (app f (app g z)) z
    let p := lam t fun w => piT (app d w) fun e => app l (pair u w e)
    let data := lam x fun i => lam (app a i) fun y =>
      lam (app d (pair t i y)) fun e => refl (pair u (pair t i y) e)
    let s' := lam t fun w => split w p (asT data (piT x fun i => piT (app a i) fun y => app p (pair t i y)))
    let s := lam u fun z => split z l (asT s' (piT t fun w => piT (app d w) fun e => app l (pair u w e)))
    let k' := lam x fun i => lam (row x a d i) fun w =>
      let m := lam (row x a d i) fun q => app r (pair v i q)
      split w m (asT (lam (app a i) fun y => lam (app d (pair t i y)) fun e =>
        refl (pair v i (pair (row x a d i) y e)))
        (piT (app a i) fun y => piT (app d (pair t i y)) fun e => app m (pair (row x a d i) y e)))
    let k := lam v fun z => split z r (asT k' (piT x fun i => piT (row x a d i) fun w => app r (pair v i w)))
    let eqh := app (app (app (app (app (app qi u) v) f) g)
      (asT s (piT u fun z => path (app g (app f z)) z)))
      (asT k (piT v fun z => path (app f (app g z)) z))
    fst (fst (app (ua u v) (pair (equiv u v) f eqh)))

def assocArgs := arr (qinvType 0) assocRule

theorem assocChecked : Every .empty assocBody.read assocArgs.read :=
  verified (t:=assocBody) (a:=assocArgs) 120 (by unfold derivable; decide +kernel)
end Nest
open TT.Form

def regroup (x a d : Form) :=
  Form.sum x fun i => Form.sum (app a i) fun y => app d (pair (Form.sum x (app a)) i y)
def associate := all (U 0) fun x => all (arr x (U 0)) fun a =>
  let t := Form.sum x (app a)
  all (arr t (U 0)) fun d => eq (Form.sum t (app d)) (regroup x a d)
def assocOp := Expr.two .app Nest.assocBody.read (qinvRule 0).read
theorem assocTyped (Γ : Env) : Judges Γ assocOp (associate 0) := by
  have h : Judges Γ Nest.assocBody.read Nest.assocArgs.read := Nest.assocChecked.closed 0 Γ
  exact h.app (qinv Γ 0)

end RSTT.FlatParameters.Derivation.Distribute
