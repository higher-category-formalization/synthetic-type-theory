import FlatParameters.DisjunctionCone
import FlatParameters.HornSeparation

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! A cone above a horn point contains the value, both restrictions
and the compatibility of those restrictions with the given path. -/

def proofAt (b e u : Form) := either (top e u) (bot b u)
def pathPair (b e t x y h u z : Form) :=
  cone (top e u) (bot b u) t (leftValue e y u) (rightValue b x u) (corner b e t x y h u) z
def atVertex (b e t x y h u : Form) := sum t (pathPair b e t x y h u)
def family (a b e m t x y h : Form) :=
  all (tri a m) fun u => arr (proofAt b e u) (atVertex b e t x y h u)

def toHorn :=
  lam logical fun d => frame lam fun a b e m s =>
  arrows lam a b e fun t x y h =>
  lam (tri a m) fun u => lam (proofAt b e u) fun w =>
    let k := five d (top e u) (bot b u) (two s (fst u) e) (two s (fst (snd u)) b) w
    four k t (leftValue e y u) (rightValue b x u) (corner b e t x y h u)

def familyType := frame all fun a b e m _ =>
  arrows all a b e (family a b e m)

theorem familyChecked : Every .empty (toHorn 0) (arr logical familyType 0) :=
  validate (by unfold accepts; decide +kernel)

def familyOp := Expr.two .app (toHorn 0) operation
theorem familyTyped (Γ : Env) : Judges Γ familyOp (familyType 0) := by
  have t : Judges Γ (toHorn 0) (arr logical familyType 0) := familyChecked.closed 0 Γ
  exact t.app (operationTyped Γ)

def alongEquiv :=
  lam (U 0) fun x => lam (U 0) fun y => lam (arr x y) fun f =>
  lam (isEquiv x y f) fun e => lam (arr y (U 0)) fun m =>
  lam y fun j => lam (app m j) fun k =>
    let s := fst (app e j)
    let i := fst s
    let l := back 0 y (app f i) j (snd s)
    pair (sum x fun u => app m (app f u)) i (carry 0 y m j k (app f i) l)

def alongType :=
  all (U 0) fun x => all (U 0) fun y => all (arr x y) fun f =>
  arr (isEquiv x y f) (all (arr y (U 0)) fun m => all y fun j =>
    arr (app m j) (sum x fun u => app m (app f u)))

theorem alongChecked : Every .empty (alongEquiv 0) (alongType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Seam
