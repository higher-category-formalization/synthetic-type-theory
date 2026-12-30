import FlatParameters.GluingCut
import FlatParameters.HornSeparation

/-! A comparison at the ordinate decides between an entire
triangle and its bottom edge on the zero locus. The argument
uses two bounds on the interval component. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000

def op (a : Form) := arr a (arr a a)
def symmetric (a m : Form) := all a fun x => all a fun y => eq (two m x y) (two m y x)

def boundType := all (U 0) fun a => all a fun b => all (op a) fun m =>
  arr (lowerBound a b m) (arr (symmetric a m)
    (all a fun x => all a fun y => arr (ord m x y) (arr (eq y b) (eq x b))))

def bound := lam (U 0) fun a => lam a fun b => lam (op a) fun m =>
  lam (lowerBound a b m) fun v => lam (symmetric a m) fun c =>
  lam a fun x => lam a fun y => lam (ord m x y) fun h => lam (eq y b) fun p =>
    let z := two m x y
    let u := two m x b
    let r := chain 0 a x z u (back 0 a z x h) (ap (app m x) p)
    let s := chain 0 a u (two m b x) b (two c x b) (app v x)
    chain 0 a x u b r s

theorem boundChecked : Every .empty (bound 0) (boundType 0) :=
  validate (by unfold accepts; decide +kernel)

def mereEither := all (U 0) fun p => all (U 0) fun q => mere (either p q)

def mereTerm := lam (truncation 0) fun u =>
  lam (U 0) fun p => lam (U 0) fun q => fst (snd (app u (plus p q)))

theorem mereChecked : Every .empty (mereTerm 0) (arr (truncation 0) mereEither 0) :=
  validate (by unfold accepts; decide +kernel)

def moveEither := all (U 0) fun p => all (U 0) fun q =>
  all (U 0) fun k => all (U 0) fun h =>
    arr (arr p k) (arr (arr q h) (arr (either p q) (either k h)))

def moveTerm := lam (result 0) fun recursor => lam (introType 0) fun inc =>
  lam mereEither fun prop => lam (U 0) fun p => lam (U 0) fun q =>
  lam (U 0) fun k => lam (U 0) fun h =>
  lam (arr p k) fun f => lam (arr q h) fun g =>
    let y := either k h
    let v := two inc k h
    let l := lam p fun x => app (fst v) (app f x)
    let r := lam q fun x => app (snd v) (app g x)
    let s := two prop k h
    two (five recursor p q y l r) (const p s) (const q s)

def moveArgs := arr (result 0) (arr (introType 0) (arr mereEither moveEither))

theorem moveChecked : Every .empty (moveTerm 0) (moveArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def propEither := Expr.two .app (mereTerm 0) (.basic (.truncElim 0))

theorem propEitherTyped (Γ : Env) : Judges Γ propEither (mereEither 0) := by
  have s : Judges Γ (mereTerm 0) (arr (truncation 0) mereEither 0) := mereChecked.closed 0 Γ
  exact s.app (.basic (.truncElim 0))

def moveOp := Expr.two .app (evaluate (moveTerm 0) (Disjunction.choice 0) (introOp 0)) propEither

theorem moveTyped (Γ : Env) : Judges Γ moveOp (moveEither 0) := by
  have s : Judges Γ (moveTerm 0) (moveArgs 0) := moveChecked.closed 0 Γ
  have t := ((s.app (Disjunction.choiceTyped Γ 0)).app (introTyped Γ 0)).app (propEitherTyped Γ)
  exact t

end RSTT.FlatParameters.Derivation.GluingHorn
