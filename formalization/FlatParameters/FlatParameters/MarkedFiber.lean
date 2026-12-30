import FlatParameters.MarkedPoint
import FlatParameters.MarkedSum

/-! The total space of homotopy fibers recovers the source of the
map, compatibly with the marked point. -/
namespace RSTT.FlatParameters.Derivation.MarkDistribution
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 6200000

namespace Total
open Script
def total (a b f : Script) := sig b (fiberT a f)
def erase (a b f : Script) := lam (total a b f) fun z => fst (snd z)
def send (a b f : Script) := lam a fun x =>
  pair (total a b f) (app f x) (pair (fiberT a f (app f x)) x (refl (app f x)))
def forgetRule := piT (U 0) fun a => piT (U 0) fun b =>
  piT (arr a b) fun f => eqv (total a b f) a (erase a b f)
def forgetBody := lam (qinvType 0) fun qi => lam (U 0) fun a => lam (U 0) fun b =>
  lam (arr a b) fun f =>
    let t := total a b f
    let g := erase a b f
    let k := send a b f
    let m := fun z => path (app k (app g z)) z
    let p := lam t fun z => split z (lam t m) (lam b fun y => lam (fiberT a f y) fun u =>
      split u (lam (fiberT a f y) fun v => m (pair t y v))
        (lam a fun x => lam (path (app f x) y) fun e =>
          let motive := lam b fun w => lam (path (app f x) w) fun q =>
            m (pair t w (pair (fiberT a f w) x q))
          elim 0 b (app f x) motive (refl (app k x)) y e))
    app (app (app (app (app (app qi t) a) g) k) p) (lam a refl)
def forgetArgs := arr (qinvType 0) forgetRule
theorem forgetChecked : Every .empty forgetBody.read forgetArgs.read :=
  verified (t:=forgetBody) (a:=forgetArgs) 100 (by unfold derivable; decide +kernel)
end Total

open TT.Form TT.Induction Disjunction
def fibers (a b f : Form) := lam b (Form.fiber a f)
def total (a b f : Form) := Form.sum b (Form.fiber a f)
def erase (a b f : Form) := lam (total a b f) fun z => fst (snd z)
def eraseRule := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  isEquiv (total a b f) a (erase a b f)
def eraseOp := Expr.two .app Total.forgetBody.read (qinvRule 0).read
theorem eraseTyped (Γ : Env) : Judges Γ eraseOp (eraseRule 0) := by
  have h : Judges Γ Total.forgetBody.read Total.forgetArgs.read := Total.forgetChecked.closed 0 Γ
  exact h.app (qinv Γ 0)

def fiberRule := all (U 0) fun w => all (U 0) fun a => all (U 0) fun b =>
  all (arr a b) fun f => all b fun x => all (Form.fiber a f x) fun t =>
    eq (mark w a (fst t)) (dependent w b (fibers a b f) x t)
def fiberBody := lam pointedRule fun pt => lam eraseRule fun k => lam sumRule fun s =>
  lam (U 0) fun w => lam (U 0) fun a => lam (U 0) fun b =>
  lam (arr a b) fun f => lam b fun x => lam (Form.fiber a f x) fun t =>
    let l := mark w a (fst t)
    let m := original w b (fibers a b f) x t
    let r := dependent w b (fibers a b f) x t
    let z := pair (total a b f) x t
    let p := six pt w (total a b f) a (erase a b f) (three k a b f) z
    chain 1 (U 0) l m r (back 1 (U 0) m l p) (five s w b (fibers a b f) x t)
def fiberArgs := arr pointedRule (arr eraseRule (arr sumRule fiberRule))
theorem fiberChecked : Every .empty (fiberBody 0) (fiberArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def fiberOp := Expr.two .app (evaluate (fiberBody 0) pointedOp eraseOp) sumOp
theorem fiberTyped (Γ : Env) : Judges Γ fiberOp (fiberRule 0) := by
  have h : Judges Γ (.two .app (fiberBody 0) pointedOp) (arr eraseRule (arr sumRule fiberRule) 0) :=
    (fiberChecked.app pointedReady).closed 0 Γ
  exact (h.app (eraseTyped Γ)).app (sumTyped Γ)
end RSTT.FlatParameters.Derivation.MarkDistribution
