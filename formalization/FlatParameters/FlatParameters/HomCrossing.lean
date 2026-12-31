import FlatParameters.HomTriangles

/-! Keep the endpoint witnesses when replacing either outer row by
the diagonal. At the fixed face the required difference is reflexivity. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Square
open Difference (diff)

def diagonal (i z : Form) := lam i fun j => val z j j
def middle (i b e t a d z : Form) :=
  Edge.put i b e t a d (diagonal i z) (left z b) (right z e)
def expanded (i b e t a d z j : Form) :=
  Edge.put i b e t a d (row z j) (left z j) (right z j)
def crossing (upper : Bool) (i b e t a d z : Form) :=
  eq (expanded i b e t a d z (if upper then e else b)) (middle i b e t a d z)

def acceptType (n : Nat) := all (U n) fun t => all t fun x => all t fun z =>
  all (eq x z) fun p => all (eq x x) fun h =>
  arr (eq h (refl x)) (eq h (diff n t x x z p p))
def accept (n : Nat) := lam (Difference.same n) fun c =>
  lam (U n) fun t => lam t fun x => lam t fun z => lam (eq x z) fun p =>
  lam (eq x x) fun h => lam (eq h (refl x)) fun q =>
    let w := eq x x
    let k := diff n t x x z p p
    chain n w h (refl x) k q (back n w k (refl x) (four c t x z p))
def acceptArgs (n : Nat) := arr (Difference.same n) (acceptType n)
theorem acceptChecked : Every .empty (accept 0 0) (acceptArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
def acceptOp := Expr.two .app (accept 0 0) (Difference.sameBody 0 0)
theorem acceptReady : Every .empty acceptOp (acceptType 0 0) :=
  acceptChecked.app Difference.sameChecked

def cross (n : Nat) (upper : Bool) := lam (acceptType n) fun k => lam (Edge.rule n) fun p =>
  args n lam fun i b e _ _ _ t _ _ a d z => lam (solution n upper i b e t a d z) fun u =>
    let h := fst u
    let l := fst (snd u)
    let r := snd (snd u)
    let j := if upper then e else b
    let v := five p i t (diagonal i z) (row z j) h
    let w := six v b e a d (left z b) (right z e)
    let l' := if upper then l else six k t (val z b b) a (left z b) (app h b) l
    let r' := if upper then six k t (val z e e) d (right z e) (app h e) r else r
    four w (left z j) (right z j) l' r'

def crossType (n : Nat) (upper : Bool) := args n all fun i b e _ _ _ t _ _ a d z =>
  arr (solution n upper i b e t a d z) (crossing upper i b e t a d z)
def crossArgs (n : Nat) (upper : Bool) := arr (acceptType n) (arr (Edge.rule n) (crossType n upper))

theorem crossChecked0Lower : Every .empty
    (cross 0 false 0) (crossArgs 0 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem crossChecked0Upper : Every .empty
    (cross 0 true 0) (crossArgs 0 true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem crossChecked1Lower : Every .empty
    (cross 1 false 0) (crossArgs 1 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem crossChecked1Upper : Every .empty
    (cross 1 true 0) (crossArgs 1 true 0) :=
  validate (by unfold accepts; decide +kernel)

def crossOp (n : Nat) (upper : Bool) := evaluate (cross n upper 0) (shift n acceptOp) (Edge.ruleOp n)
theorem crossTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) (upper : Bool) :
    Judges Γ (crossOp n upper) (crossType n upper 0) := by
  have h : Judges Γ (cross n upper 0) (crossArgs n upper 0) := by
    rcases hn with rfl | rfl <;> cases upper
    · exact crossChecked0Lower.closed 0 Γ
    · exact crossChecked0Upper.closed 0 Γ
    · exact crossChecked1Lower.closed 0 Γ
    · exact crossChecked1Upper.closed 0 Γ
  have c := acceptReady.closed n Γ
  have k := Edge.typed Γ n hn
  cases upper <;> exact (h.app c).app k

end Square
end RSTT.FlatParameters.Derivation.HomLocality
