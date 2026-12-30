import FlatParameters.JoinDecode
import FlatParameters.JoinEvaluation

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Restore the actual matching paths in the transported cone. -/

def restored (p q t l r g a u v h : Form) := lam p fun x => lam q fun y =>
  decode t a (app l x) (app r y) (edge p q g x y) (app u x) (app v y) (two h x y)

def restoring :=
  lam roundTripType fun d => lam reviseType fun e =>
  span 0 lam fun p q t l r g => maps 0 lam p q fun a u v h =>
    let c := lam p fun x => lam q fun y =>
      three (five d t a (app l x) (app r y) (edge p q g x y))
        (app u x) (app v y) (two h x y)
    two (six e p q a u v (restored p q t l r g a u v h)) h c

def restoreType := span 0 all fun p q t l r g => maps 0 all p q fun a u v h =>
  arr (pointed p q a u v (restored p q t l r g a u v h)) (pointed p q a u v h)

theorem restoreChecked :
    Every .empty (restoring 0) (arr roundTripType (arr reviseType restoreType) 0) :=
  validate (by unfold accepts; decide +kernel)

def restore := two restoring roundTrip revise

theorem restoredChecked : Every .empty (restore 0) (restoreType 0) :=
  (restoreChecked.app roundTripChecked).app reviseChecked

def combine :=
  lam evaluationType fun k => lam restoreType fun b =>
  span 0 lam fun p q t l r g =>
  lam (rule 0 p q t l r g) fun e => lam t fun z => lam (mere t) fun prop =>
  maps 0 lam p q fun a u v h =>
    let d := lam (Form.prod p q) fun z =>
      liftPath t a (app l (fst z)) (app r (snd z)) (app g z)
        (app u (fst z)) (app v (snd z)) (two h (fst z) (snd z))
    let f := three (four (six k p q t l r g) e z prop a) u v d
    app (four (six b p q t l r g) a u v h) f

def coneRule (p q : Form) := maps 0 all p q (pointed p q)
def combineType := span 0 all fun p q t l r g =>
  arr (rule 0 p q t l r g) (arr t (arr (mere t) (coneRule p q)))

theorem combineChecked :
    Every .empty (combine 0) (arr evaluationType (arr restoreType combineType) 0) :=
  validate (by unfold accepts; decide +kernel)

def combined := two combine onAll restore
theorem combinedChecked : Every .empty (combined 0) (combineType 0) :=
  (combineChecked.app onAllChecked).app restoredChecked

end RSTT.FlatParameters.Derivation.Seam
