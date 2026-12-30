import FlatParameters.GluingInnerCut

/-! Replace Q by K ∨ (Q ∧ W), where K is independent of the point.
On W these predicates agree when K implies Q there. The replacement
has the global-or-face cover as soon as Q ∧ W implies K or H on the
comparison test. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def both (q w i : Form) := Form.prod (app q i) (app w i)
def modified (t q w k : Form) := lam t fun i => either k (both q w i)

def variables (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form) :=
  bind (U 0) fun t => bind (arr t (U 0)) fun q =>
  bind (arr t (U 0)) fun w => bind (U 0) (body t q w)

def top (t q w k : Form) := all t fun i => arr (app w i) (arr k (app q i))
def onTest (t h q w k c : Form) :=
  all t fun i => arr (app w i) (arr (app q i) (arr (app c i) (either k (app h i))))

def forth := variables all fun t q w k =>
  all t fun i => arr (app w i) (arr (app q i) (app (modified t q w k) i))
def forthTerm := lam (introType 0) fun inc =>
  variables lam fun t q w k => lam t fun i => lam (app w i) fun l => lam (app q i) fun a =>
    app (snd (two inc k (both q w i))) (pair (both q w i) a l)

def backRule := variables all fun t q w k => arr (top t q w k) (arr (predProp t q)
  (all t fun i => arr (app w i) (arr (app (modified t q w k) i) (app q i))))
def backTerm := lam (result 0) fun recursor => variables lam fun t q w k =>
  lam (top t q w k) fun h => lam (predProp t q) fun a => lam t fun i => lam (app w i) fun l =>
    let y := both q w i
    two (five recursor k y (app q i) (two h i l) (lam y fst))
      (const k (app a i)) (const y (app a i))

def caseType := variables all fun t q w k =>
  all (arr t (U 0)) fun h => all (arr t (U 0)) fun c =>
    arr (onTest t h q w k c) (covered t h (modified t q w k) c)

def caseTerm := lam (introType 0) fun inc => lam moveEither fun move =>
  lam (result 0) fun recursor => lam mereEither fun prop =>
  variables lam fun t q w k => lam (arr t (U 0)) fun h => lam (arr t (U 0)) fun c =>
  lam (onTest t h q w k c) fun v => lam t fun i =>
  lam (app (modified t q w k) i) fun z => lam (app c i) fun e =>
    let a := everywhere t (modified t q w k)
    let b := app h i
    let y := both q w i
    let f := lam k fun x => lam t fun j => app (fst (two inc k (both q w j))) x
    let l := lam k fun x => app (fst (two inc a b)) (app f x)
    let r := lam y fun x => app (six move k b a b f (lam b id)) (four v i (snd x) (fst x) e)
    let u := two prop a b
    three (five recursor k y (either a b) l r) (const k u) (const y u) z

def caseArgs := arr (introType 0) (arr moveEither (arr (result 0) (arr mereEither caseType)))

theorem forthChecked : Every .empty (forthTerm 0) (arr (introType 0) forth 0) :=
  validate (by unfold accepts; decide +kernel)
theorem backChecked : Every .empty (backTerm 0) (arr (result 0) backRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem caseChecked : Every .empty (caseTerm 0) (caseArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def forthOp := Expr.two .app (forthTerm 0) (introOp 0)
def backOp := Expr.two .app (backTerm 0) (Disjunction.choice 0)
def caseOp := evaluate (evaluate (caseTerm 0) (introOp 0) moveOp) (Disjunction.choice 0) propEither

theorem forthTyped (Γ : Env) : Judges Γ forthOp (forth 0) :=
  (forthChecked.closed 0 Γ).app (introTyped Γ 0)

theorem backTyped (Γ : Env) : Judges Γ backOp (backRule 0) :=
  (backChecked.closed 0 Γ).app (Disjunction.choiceTyped Γ 0)

theorem caseTyped (Γ : Env) : Judges Γ caseOp (caseType 0) :=
  ((((caseChecked.closed 0 Γ).app (introTyped Γ 0)).app (moveTyped Γ)).app
    (Disjunction.choiceTyped Γ 0)).app (propEitherTyped Γ)

end RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
