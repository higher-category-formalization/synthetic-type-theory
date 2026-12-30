import FlatParameters.JoinPaths

/-! Ordinary recursion on the join. The propositional seam is
transport along glue in a constant family followed by agreement. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def agree (p q f k : Form) := all p fun x => all q fun y => eq (app f x) (app k y)
def maps (i : Nat) (bind : Binder) (p q : Form)
    (body : Form → Form → Form → Form → Form) :=
  bind (U i) fun a => bind (arr p a) fun f => bind (arr q a) fun k =>
  bind (agree p q f k) (body a f k)

def mapped (p q t l r a f k : Form) :=
  sum (arr t a) fun s => Form.prod (agreement p l s f) (agreement q r s k)

def recursionType (i : Nat) :=
  span i all fun p q t l r g =>
  arr (extend i p q t l r g) (maps i all p q fun a f k _ => mapped p q t l r a f k)

def constantType (i : Nat) := all (U i) fun t => all (U i) fun a => all t fun x =>
  all a fun u => all t fun y => all (eq x y) fun e =>
    eq (carry i t (const t a) x u y e) u

def constantLaw (i : Nat) := lam (U i) fun t => lam (U i) fun a => lam t fun x =>
  lam a fun u => lam t fun y => lam (eq x y) fun e =>
    let m := lam t fun z => lam (eq x z) fun w =>
      eq (carry i t (const t a) x u z w) u
    induction i t x m (refl u) y e

theorem constantChecked : Every .empty (constantLaw 0 0) (constantType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def recursion (i : Nat) :=
  lam (constantType i) fun b =>
  span i lam fun p q t l r g =>
  lam (extend i p q t l r g) fun e =>
  maps i lam p q fun a f k h =>
    let d := const t a
    let w := lam p fun x => lam q fun y =>
      let z := edge p q g x y
      let a₀ := app l x
      let a₁ := app r y
      let u := app f x
      chain i a (carry i t d a₀ u a₁ z) u (app k y)
        (six b t a a₀ u a₁ z) (two h x y)
    four e d f k w

def recursionInputs (i : Nat) := arr (constantType i) (recursionType i)

theorem recursionChecked : Every .empty (recursion 0 0) (recursionInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def recursor := app (recursion 0) (constantLaw 0)
theorem recursorChecked : Every .empty (recursor 0) (recursionType 0 0) :=
  recursionChecked.app constantChecked

end RSTT.FlatParameters.Derivation.Disjunction
