import FlatParameters.MarkedPower

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open MarkDistribution (mark)
def fields (b : Disjunction.Binder) (k : Form → Form → Form → Form → Form) :=
  b (U 0) fun w => b (U 0) fun s => b (arr s (U 0)) fun a =>
  b (all s (app a)) (k w s a)
def pred (w s x y : Form) := all s fun i => arr w (eq (app y i) (app x i))
def markRow (w s a x : Form) :=
  all s fun i => mark w (app a i) (app x i)
def pointRule := fields all fun w s a x => all (all s (app a)) fun y =>
  eq (arr w (eq y x)) (pred w s x y)
def pointBody := lam byEquiv fun ua => lam Relative.strong fun fe =>
  lam (change all) fun vary => lam (exchange all) fun swap =>
  fields lam fun w s a x => lam (all s (app a)) fun y =>
    let e := four ua (eq y x) (Relative.links s y x) (Relative.pointwise s a y x) (four fe s a y x)
    let k := four vary w (const w (eq y x)) (const w (Relative.links s y x)) (const w e)
    let h := three swap w s (lam w fun _ => lam s fun i => eq (app y i) (app x i))
    chain 1 (U 0) (arr w (eq y x)) (arr w (Relative.links s y x)) (pred w s x y) k h
def pointArgs := arr byEquiv (arr Relative.strong (arr (change all) (arr (exchange all) pointRule)))
def markRule := fields all fun w s a x =>
  eq (mark w (all s (app a)) x) (markRow w s a x)
def markBody := lam pointRule fun h => lam (change Form.sum) fun vary => lam law fun dist =>
  fields lam fun w s a x =>
    let d := all s (app a)
    let k := four vary d (lam d fun y => arr w (eq y x)) (lam d (pred w s x)) (four h w s a x)
    let t := three dist s a (lam s fun i => lam (app a i) fun y => arr w (eq y (app x i)))
    let m := Form.sum d (pred w s x)
    chain 1 (U 0) (mark w d x) m (markRow w s a x) k (back 1 (U 0) (markRow w s a x) m t)
def markArgs := arr pointRule (arr (change Form.sum) (arr law markRule))
theorem pointBodyChecked : Every .empty (pointBody 0) (pointArgs 0) :=
  validate (by unfold accepts; decide +kernel)

theorem markBodyChecked : Every .empty (markBody 0) (markArgs 0) :=
  validate (by unfold accepts; decide +kernel)


def pointOp := evaluate (evaluate (pointBody 0) (asType 0) strongProof.read) onPi reverseOp
theorem pointTyped (Γ : Env) : Judges Γ pointOp (pointRule 0) := by
  have k : Judges Γ (evaluate (pointBody 0) (asType 0) strongProof.read)
      (arr (change all) (arr (exchange all) pointRule) 0) :=
    ((pointBodyChecked.app byEquivReady).app Relative.strongChecked).closed 0 Γ
  exact (k.app (piTyped Γ)).app (reverseTyped Γ)
def markOp := Expr.two .app (evaluate (markBody 0) pointOp onSum) lawOp
theorem markTyped (Γ : Env) : Judges Γ markOp (markRule 0) := by
  have h : Judges Γ (markBody 0) (markArgs 0) := markBodyChecked.closed 0 Γ
  exact ((h.app (pointTyped Γ)).app (sumTyped Γ)).app (lawTyped Γ)
end RSTT.FlatParameters.Derivation.SectionProduct
