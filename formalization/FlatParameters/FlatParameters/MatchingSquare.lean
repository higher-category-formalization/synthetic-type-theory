import FlatParameters.MatchingCancel

/-! A commutative square with vertical equivalences transfers
invertibility in both directions. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def preType := all (U 0) fun a => all (U 0) fun b => all (U 0) fun c =>
  all (arr a b) fun f => all (arr b c) fun g => all (arr a c) fun h =>
  arr (isEquiv a b f) (arr (isEquiv a c h)
    (arr (all a fun x => eq (app g (app f x)) (app h x)) (isEquiv b c g)))
theorem preTyped (Γ : Env) : Judges Γ Limits.cancelOp (preType 0) := Limits.cancelReady Γ

def iffT (x y : Form) := Form.prod (arr x y) (arr y x)
def square (a u v f g : Form) := all a fun x =>
  eq (app g (app u x)) (app v (app f x))
def compare (a b c d _u _v f g : Form) :=
  iffT (isEquiv a c f) (isEquiv b d g)
def squares (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (U 0) fun c => k (U 0) fun d =>
  k (arr a b) fun u => k (arr c d) fun v => k (arr a c) fun f => k (arr b d) fun g =>
  k (isEquiv a b u) fun h => k (isEquiv c d v) fun e =>
  k (square a u v f g) (body a b c d u v f g h e)
def squareBody := lam composite fun cmp => lam preType fun pre => lam postType fun after =>
  squares lam fun a b c d u v f g h e p =>
    let l := lam (isEquiv a c f) fun t =>
      let w := two (five cmp a c d f v) t e
      three (six pre a b d u g (compose a v f)) h w p
    let r := lam (isEquiv b d g) fun t =>
      let w := two (five cmp a b d u g) h t
      let q := lam a fun x => back 0 d (app g (app u x)) (app v (app f x)) (app p x)
      three (six after a c d f v (compose a g u)) e w q
    pair (compare a b c d u v f g) l r

def squareType := squares all fun a b c d u v f g _ _ _ => compare a b c d u v f g
def squareArgs := arr composite (arr preType (arr postType squareType))
theorem squareChecked : Every .empty (squareBody 0) (squareArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def squareOp := Expr.two .app (evaluate (squareBody 0) Factor.composite Limits.cancelOp) postOp
theorem squareTyped (Γ : Env) : Judges Γ squareOp (squareType 0) := by
  have k : Judges Γ (squareBody 0) (squareArgs 0) := squareChecked.closed 0 Γ
  exact ((k.app (compositeReady Γ)).app (preTyped Γ)).app (postTyped Γ)

end RSTT.FlatParameters.Derivation.Matching
