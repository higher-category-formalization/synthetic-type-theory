import FlatParameters.ShortSeam

/-! Repack matching sections after inspecting the two dependent pairs. -/
namespace RSTT.FlatParameters.Derivation.ShortSeam
open TT Script
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

def etaBody := lam (U 0) fun i => lam i fun b => lam i fun e => lam (arr i (U 0)) fun a =>
  let x := piT i (app a)
  let y := arr i (app a e)
  let r := fun f g => path (app f e) (app g b)
  let v := fun f => sig y (r f)
  let c := sig x v
  let rebuilt := fun z => pair c (fst z) (pair (v (fst z)) (fst (snd z)) (snd (snd z)))
  let m := fun z => path (rebuilt z) z
  lam c fun z => split z (lam c m) (lam x fun f => lam (v f) fun u =>
    split u (lam (v f) fun w => m (pair c f w))
      (lam y fun g => lam (r f g) fun p => refl (pair c f (pair (v f) g p))))

def etaRule := piT (U 0) fun i => piT i fun b => piT i fun e => piT (arr i (U 0)) fun a =>
  let v := fun f => sig (arr i (app a e)) fun g => path (app f e) (app g b)
  let c := sig (piT i (app a)) v
  piT c fun z => path (pair c (fst z) (pair (v (fst z)) (fst (snd z)) (snd (snd z)))) z

theorem etaChecked : Every .empty etaBody.read etaRule.read :=
  verified (t:=etaBody) (a:=etaRule) 110 (by unfold derivable; decide +kernel)

def etaGoal := Form.all (Form.U 0) fun i => Form.all i fun b => Form.all i fun e =>
  Form.all (Form.arr i (Form.U 0)) fun a => Form.all (seams i b e a) fun z =>
    Form.eq (record i b e a (Form.fst z) (Form.fst (Form.snd z)) (Form.snd (Form.snd z))) z
def etaOp := etaBody.read

theorem etaTyped (Γ : Env) : Judges Γ etaOp (etaGoal 0) := etaChecked.closed 0 Γ

end RSTT.FlatParameters.Derivation.ShortSeam
