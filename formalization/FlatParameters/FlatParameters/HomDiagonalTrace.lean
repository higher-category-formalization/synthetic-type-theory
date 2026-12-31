import FlatParameters.HomGrid
import FlatParameters.RelativeTrace

/-! Read the two diagonal vertices as points on the actual horn using
the same order proofs as the diagonal. No strict order proof equality
is needed. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Diagonal
open Horn (tri shape atPoint frame reflexive condition)
open Relative (bounded lines cut trace)

def square (i t : Form) := arr i (arr i t)
def diff (i f g : Form) := lam i fun u => lam i fun v => eq (two f u v) (two g u v)
def start (i b f g : Form) := all i fun u => eq (two f u b) (two g u b)
def finish (i e f g : Form) := all i fun v => eq (two f e v) (two g e v)
def triMap (i m f : Form) := lam (tri i m) fun z => two f (fst z) (fst (snd z))
def pathOnHorn (i b e m c : Form) := lam (shape i b e m) fun z =>
  three (fst c) (fst (fst z)) (fst (snd (fst z))) (snd z)
def extension (i b e m f g c : Form) :=
  trace i b e m (triMap i m f) (triMap i m g) (pathOnHorn i b e m c)
def diagonal (i f g : Form) := all i fun u => eq (two f u u) (two g u u)
def agreement (b e l r h : Form) := Form.prod (eq (app h b) (app l b)) (eq (app h e) (app r e))
def solution (i b e f g l r : Form) := Form.sum (diagonal i f g) (agreement b e l r)

def frames (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form) :=
  frame bind fun i b e m s => bind (reflexive i m) fun v =>
  bind (U n) fun t => bind (Grid.smallPaths t) fun codes =>
  bind (condition i b e m t) fun seg =>
  bind (square i t) fun f => bind (square i t) fun g =>
  bind (start i b f g) fun l => bind (finish i e f g) fun r =>
  bind (eq (app r b) (app l e)) (body i b e m s v t codes seg f g l r)

def onCut (n : Nat) := frames n all fun i b e _ _ _ _ _ _ f g l r _ =>
  bounded i b e (diff i f g) l r
def cutBody (n : Nat) := lam (Grid.goal n) fun u =>
  frames n lam fun i b e _ s _ _ codes _ f g l r p =>
    let c := lam i fun a => lam i fun z => two codes (two f a z) (two g a z)
    three (six u i b e (diff i f g) c l) r p s
def cutArgs (n : Nat) := arr (Grid.goal n) (onCut n)
theorem cutChecked0 : Every .empty (cutBody 0 0) (cutArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem cutChecked1 : Every .empty (cutBody 1 0) (cutArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def onTriangle (n : Nat) := frames n all fun i b e m _ _ _ _ _ f g l r _ =>
  all (bounded i b e (diff i f g) l r) (extension i b e m f g)
def triBody (n : Nat) := lam (Induct.restriction n) fun u =>
  frames n lam fun i b e m _ _ t _ seg f g l r _ =>
  lam (bounded i b e (diff i f g) l r) fun c =>
    let z := shape i b e m
    two (six u z (tri i m) (lam z fst) t seg (triMap i m f)) (triMap i m g) (pathOnHorn i b e m c)
def triArgs (n : Nat) := arr (Induct.restriction n) (onTriangle n)
theorem triChecked0 : Every .empty (triBody 0 0) (triArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem triChecked1 : Every .empty (triBody 1 0) (triArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def cutOp (n : Nat) := Expr.two .app (cutBody n 0) (Grid.operation n)
def triOp (n : Nat) := Expr.two .app (triBody n 0) (Induct.restrictOp n)
theorem cutTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) : Judges Γ (cutOp n) (onCut n 0) := by
  have h : Judges Γ (cutBody n 0) (cutArgs n 0) := by
    rcases hn with rfl | rfl
    · exact cutChecked0.closed 0 Γ
    · exact cutChecked1.closed 0 Γ
  exact h.app (Grid.typed Γ n hn)
theorem triTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (triOp n) (onTriangle n 0) := by
  have h : Judges Γ (triBody n 0) (triArgs n 0) := by
    rcases hn with rfl | rfl
    · exact triChecked0.closed 0 Γ
    · exact triChecked1.closed 0 Γ
  exact h.app (Induct.restrictTyped Γ n hn)

end Diagonal
end RSTT.FlatParameters.Derivation.HomLocality
