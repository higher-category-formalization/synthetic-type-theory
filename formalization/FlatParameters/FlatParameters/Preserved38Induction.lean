import FlatParameters.HomPointInduction

/-! Path induction on the complete family of comparisons to a fixed
endpoint. The motive may observe every supplied path, and the base
case uses the constant family with pointwise reflexivity. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Ends
open Relative (links)
open HomLocality.Induct (stepTyped)

def total (i x g : Form) := Form.sum (arr i x) fun f => links i f g
def start (i x g : Form) := pair (total i x g) g (Relative.pointed i g)
def contraction (i x f g h : Form) :=
  eq (start i x g) (pair (total i x g) f h)
def property (i x : Form) :=
  lam (arr i x) fun f => lam (arr i x) fun g => lam (links i f g) (contraction i x f g)
def paths := all (U 0) fun i => all (U 1) fun x =>
  all (arr i x) fun f => all (arr i x) fun g => all (links i f g) (contraction i x f g)
def contract := lam (HomLocality.Induct.inductionType 1) fun k =>
  lam (U 0) fun i => lam (U 1) fun x =>
    four k i x (property i x) (lam (arr i x) fun v => refl (start i x v))
def certificate := arr (HomLocality.Induct.inductionType 1) paths
theorem contractChecked : Every .empty (contract 0) (certificate 0) :=
  validate (by unfold accepts; decide +kernel)
def pathOp := Expr.two .app (contract 0) (HomLocality.Induct.step 1)
theorem pathTyped (Γ : Env) : Judges Γ pathOp (paths 0) :=
  (contractChecked.closed 0 Γ).app (stepTyped Γ 1 (.inr rfl))

def pointwise (i a f : Form) := all i fun j => eq (app f j) a
def motives (n : Nat) (i x a : Form) :=
  all (arr i x) fun f => arr (pointwise i a f) (U n)
def initial (i a d : Form) := two d (const i a) (const i (refl a))
def natural (i x a d : Form) :=
  arr (initial i a d) (all (arr i x) fun f => all (pointwise i a f) (two d f))
def rule (n : Nat) := all (U 0) fun i => all (U 1) fun x => all x fun a =>
  all (motives n i x a) (natural i x a)
def descend (n : Nat) := lam paths fun path =>
  lam (U 0) fun i => lam (U 1) fun x => lam x fun a =>
  lam (motives n i x a) fun d => lam (initial i a d) fun z =>
  lam (arr i x) fun f => lam (pointwise i a f) fun p =>
    let g := const i a
    let s := total i x g
    let m := lam s fun q => two d (fst q) (snd q)
    carry n s m (start i x g) z (pair s f p) (five path i x f g p)
def args (n : Nat) := arr paths (rule n)
theorem checked0 : Every .empty (descend 0 0) (args 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (descend 1 0) (args 1 0) :=
  validate (by unfold accepts; decide +kernel)
def eliminate (n : Nat) := Expr.two .app (descend n 0) pathOp
theorem eliminateTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (eliminate n) (rule n 0) := by
  have k : Judges Γ (descend n 0) (args n 0) := by
    rcases hn with rfl | rfl
    · exact checked0.closed 0 Γ
    · exact checked1.closed 0 Γ
  exact k.app (pathTyped Γ)

end Ends
end RSTT.FlatParameters.Derivation.Preserved38
