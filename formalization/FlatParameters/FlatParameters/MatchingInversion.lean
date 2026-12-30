import FlatParameters.MatchingSections
import FlatParameters.RelativeOrder
import FlatParameters.RelativeSplit
import FlatParameters.ShortEdgesFrame

/-! To prove equivalence it is enough to give every value
a specified preimage and lift equality of outputs. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def quasi := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  all (arr b a) fun g => arr (all a fun x => eq (app g (app f x)) x)
    (arr (all b fun y => eq (app f (app g y)) y) (isEquiv a b f))
def separation (a f : Form) := all a fun x => all a fun y =>
  arr (eq (app f x) (app f y)) (eq x y)
def covers (a b f : Form) := all b (Form.fiber a f)
def equivalence := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  arr (separation a f) (arr (covers a b f) (isEquiv a b f))
def applyInv := lam quasi fun inv =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f =>
  lam (separation a f) fun k => lam (covers a b f) fun s =>
    let g := lam b fun y => fst (app s y)
    let l := lam a fun x => three k (app g (app f x)) x (snd (app s (app f x)))
    six inv a b f g l (lam b fun y => snd (app s y))
theorem invChecked : Every .empty (applyInv 0) (arr quasi equivalence 0) :=
  validate (by unfold accepts; decide +kernel)
def invOp := Expr.two .app (applyInv 0) (qinvRule 0).read
theorem invTyped (Γ : Env) : Judges Γ invOp (equivalence 0) := by
  have h : Judges Γ (applyInv 0) (arr quasi equivalence 0) := invChecked.closed 0 Γ
  have k : Judges Γ (qinvRule 0).read (quasi 0) := qinv Γ 0
  exact h.app k

end RSTT.FlatParameters.Derivation.Matching
