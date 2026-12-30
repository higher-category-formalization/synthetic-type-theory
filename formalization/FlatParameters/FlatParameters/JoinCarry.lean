import FlatParameters.JoinTuple

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! The restriction rule applied to a property of three separate
fields avoids nested projections from the restricted data. -/

def wType (p q t l r g a u v : Form) :=
  all (Form.prod p q) (matching 0 p q t l r g (const t a) u v)

def seamAction (p q t l r g a f : Form) :=
  lam (Form.prod p q) fun z =>
    Induction.action 0 t (const t a) f (app l (fst z)) (app r (snd z)) (app g z)

def multiple (b : Disjunction.Binder) (p q t l r g a : Form)
    (body : Form → Form → Form → Form) :=
  b (arr p a) fun u => b (arr q a) fun v => b (wType p q t l r g a u v) (body u v)

def descendType := span 0 all fun p q t l r g =>
  arr (rule 0 p q t l r g) (all (U 0) fun a =>
  all (multiple all p q t l r g a fun _ _ _ => U 0) fun m =>
  arr (all (arr t a) fun f =>
    three m (restrictTo p l f) (restrictTo q r f) (seamAction p q t l r g a f))
    (multiple all p q t l r g a (three m)))

def descend :=
  lam tripleType fun k => span 0 lam fun p q t l r g =>
  lam (rule 0 p q t l r g) fun c => lam (U 0) fun a =>
    let w := lam (arr p a) fun u => lam (arr q a) (wType p q t l r g a u)
    let x := arr t a
    let i := lam x (restrictTo p l)
    let j := lam x (restrictTo q r)
    let d := lam x (seamAction p q t l r g a)
    two (six k x (arr p a) (arr q a) w i j) d (app c (const t a))

theorem descendChecked : Every .empty (descend 0) (arr tripleType descendType 0) :=
  validate (by unfold accepts; decide +kernel)

def descending := app descend triple
theorem descendingReady : Every .empty (descending 0) (descendType 0) :=
  descendChecked.app tripleReady

end RSTT.FlatParameters.Derivation.Seam
