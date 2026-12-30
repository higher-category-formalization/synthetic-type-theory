import FlatParameters.InductiveSignatures

/-! Extract the induction operation and its computation on the whole
dependent span, retaining the specified path over the seam. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Push
open TT.Form TT.Induction

def applied (p a l r f g : Form) := app (app (app (app (app p a) l) r) f) g
def along (p a l r f g : Form) := fst (applied p a l r f g)
def inputs (i : Nat) (p a l r f g d : Form) := datum i a l r f g (along p a l r f g) d
def restriction (i : Nat) (p a l r f g d : Form) := restrict i a l r f g (along p a l r f g) d
def elimination (p a l r f g d u : Form) := app (app (snd (applied p a l r f g)) d) u
def extending (p a l r f g d u : Form) := fst (elimination p a l r f g d u)
def induced (p a l r f g d u : Form) := fst (extending p a l r f g d u)
def computes (p a l r f g d u : Form) := snd (extending p a l r f g d u)
def unique (p a l r f g d u : Form) := snd (elimination p a l r f g d u)

abbrev Bind := Form → (Form → Form) → Form
def dataOver (i : Nat) (b : Bind)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  b (pushout i) fun p => b (U i) fun a => b (U i) fun l => b (U i) fun r =>
    b (arr a l) fun f => b (arr a r) fun g => b (arr (binary .pushout f g) (U i)) fun d =>
      b (inputs i p a l r f g d) (body p a l r f g d)

def target (i : Nat) := dataOver i all fun _ _ _ _ f g d _ => sections (binary .pushout f g) d
def computation (i : Nat) := dataOver i all fun p a l r f g d u =>
  eq (app (restriction i p a l r f g d) (induced p a l r f g d u)) u
def uniqueness (i : Nat) := dataOver i all fun p a l r f g d u =>
  let t := sections (binary .pushout f g) d
  all (Form.fiber t (restriction i p a l r f g d) u) (eq (extending p a l r f g d u))


abbrev Args := Form → Form → Form → Form → Form → Form → Form → Form → Form
def apply (i : Nat) (term : Args) :=
  Expr.two .app (shift i (dataOver 0 lam term 0)) (.basic (.pushElim i))
def overSpan (i : Nat) (body : Args) :=
  let p := constant (.pushElim i)
  spans i fun a l r f g => all (arr (binary .pushout f g) (U i)) fun d =>
    all (inputs i p a l r f g d) (body p a l r f g d)

def result (i : Nat) := overSpan i fun _ _ _ _ f g d _ => sections (binary .pushout f g) d
def beta (i : Nat) := overSpan i fun p a l r f g d u =>
  eq (app (restriction i p a l r f g d) (induced p a l r f g d u)) u
def contraction (i : Nat) := overSpan i fun p a l r f g d u =>
  let t := sections (binary .pushout f g) d
  all (Form.fiber t (restriction i p a l r f g d) u) (eq (extending p a l r f g d u))

theorem inducedChecked :
    Every .empty (dataOver 0 lam induced 0) (target 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem inducedTyped (Γ : Env) (i : Nat) :
    Judges Γ (apply i induced) (result i 0) :=
  (inducedChecked.closed i Γ).app (.basic (.pushElim i))

theorem computesChecked :
    Every .empty (dataOver 0 lam computes 0) (computation 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem computesTyped (Γ : Env) (i : Nat) :
    Judges Γ (apply i computes) (beta i 0) :=
  (computesChecked.closed i Γ).app (.basic (.pushElim i))

theorem uniqueChecked :
    Every .empty (dataOver 0 lam unique 0) (uniqueness 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem uniqueTyped (Γ : Env) (i : Nat) :
    Judges Γ (apply i unique) (contraction i 0) :=
  (uniqueChecked.closed i Γ).app (.basic (.pushElim i))

end Push
end RSTT.FlatParameters.Derivation
