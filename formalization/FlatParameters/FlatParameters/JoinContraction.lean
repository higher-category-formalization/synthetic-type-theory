import FlatParameters.JoinAnchors

/-! The contracting homotopies extend through the join. They make
the join a proposition whenever the corresponding side holds. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def property (i : Nat) (side : Form → Form → Form) :=
  span i all fun p q t l r g =>
    let a := side p q
    arr (extend i p q t l r g) (arr (mere a) (arr a (mere t)))

def leftPropType (i : Nat) := property i fun p _ => p
def rightPropType (i : Nat) := property i fun _ q => q

def centerType (i : Nat) := all (U i) fun t => all t fun z =>
  arr (all t (eq z)) (mere t)

def center (i : Nat) := lam (U i) fun t => lam t fun z =>
  lam (all t (eq z)) fun h => lam t fun u => lam t fun v =>
    chain i t u z v (back i t z u (app h u)) (app h v)

theorem centerChecked : Every .empty (center 0 0) (centerType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def leftProp (i : Nat) :=
  lam (centerType i) fun k => lam (leftMatchType i) fun m =>
  span i lam fun p q t l r g => lam (extend i p q t l r g) fun e =>
  lam (mere p) fun h => lam p fun x =>
    let d := based t (app l x)
    let u := paths i t p l h x
    let v := lam q (edge p q g x)
    let w := two (six m p q t l r g) h x
    three k t (app l x) (fst (four e d u v w))

def rightProp (i : Nat) :=
  lam (centerType i) fun k => lam (rightMatchType i) fun m =>
  span i lam fun p q t l r g => lam (extend i p q t l r g) fun e =>
  lam (mere q) fun h => lam q fun y =>
    let d := based t (app r y)
    let u := lam p fun x => back i t (app l x) (app r y) (edge p q g x y)
    let v := paths i t q r h y
    let w := two (six m p q t l r g) h y
    three k t (app r y) (fst (four e d u v w))

def leftPropInputs (i : Nat) := arr (centerType i) (arr (leftMatchType i) (leftPropType i))
def rightPropInputs (i : Nat) := arr (centerType i) (arr (rightMatchType i) (rightPropType i))

theorem leftPropChecked : Every .empty (leftProp 0 0) (leftPropInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rightPropChecked : Every .empty (rightProp 0 0) (rightPropInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def fromLeft := two (leftProp 0) (center 0) matchL
def fromRight := two (rightProp 0) (center 0) matchR
theorem fromLeftChecked : Every .empty (fromLeft 0) (leftPropType 0 0) :=
  (leftPropChecked.app centerChecked).app matchLChecked
theorem fromRightChecked : Every .empty (fromRight 0) (rightPropType 0 0) :=
  (rightPropChecked.app centerChecked).app matchRChecked

end RSTT.FlatParameters.Derivation.Disjunction
