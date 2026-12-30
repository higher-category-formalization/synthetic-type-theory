import FlatParameters.JoinPaths

/-! Each inhabited side supplies a contraction. Eliminate on the
path from the chosen endpoint to move the seam equation to any
overlap, keeping the glue dependent on both variables. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


def leftSection (i : Nat) (p q t l r g h x : Form) :=
  let d := based t (app l x)
  let u := paths i t p l h x
  let v := lam q (edge p q g x)
  seam i p q t l r g d u v

def rightSection (i : Nat) (p q t l r g h y : Form) :=
  let d := based t (app r y)
  let u := lam p fun x => back i t (app l x) (app r y) (edge p q g x y)
  let v := paths i t q r h y
  seam i p q t l r g d u v

def leftMatch (i : Nat) := lam (leftBaseType i) fun b =>
  span i lam fun p q t l r g => lam (mere p) fun h => lam p fun x =>
  lam p fun x' => lam q fun y =>
    let u := paths i t p l h x
    let v := edge p q g x y
    let d := based t (app l x)
    let m := lam p fun z => lam (eq x z) fun _ =>
      over i t d (app l z) (app u z) (app r y) v (edge p q g z y)
    let base := six b t (app l x) (app u x) (here i t l h x) (app r y) v
    induction i p x m base x' (two h x x')

def rightMatch (i : Nat) := lam (rightBaseType i) fun b =>
  span i lam fun p q t l r g => lam (mere q) fun h => lam q fun y =>
  lam p fun x => lam q fun y' =>
    let k := edge p q g x y
    let u := back i t (app l x) (app r y) k
    let v := paths i t q r h y
    let d := based t (app r y)
    let m := lam q fun z => lam (eq y z) fun _ =>
      over i t d (app l x) u (app r z) (app v z) (edge p q g x z)
    let base := six b t (app l x) (app r y) k (app v y) (here i t r h y)
    induction i q y m base y' (two h y y')

def leftMatchType (i : Nat) := span i all fun p q t l r g =>
  all (mere p) fun h => all p (leftSection i p q t l r g h)
def rightMatchType (i : Nat) := span i all fun p q t l r g =>
  all (mere q) fun h => all q (rightSection i p q t l r g h)

def leftInputs (i : Nat) := arr (leftBaseType i) (leftMatchType i)
def rightInputs (i : Nat) := arr (rightBaseType i) (rightMatchType i)

theorem leftMatchChecked : Every .empty (leftMatch 0 0) (leftInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rightMatchChecked : Every .empty (rightMatch 0 0) (rightInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def matchL := app (leftMatch 0) (leftBase 0)
def matchR := app (rightMatch 0) (rightBase 0)
theorem matchLChecked : Every .empty (matchL 0) (leftMatchType 0 0) :=
  leftMatchChecked.app leftBaseChecked
theorem matchRChecked : Every .empty (matchR 0) (rightMatchType 0 0) :=
  rightMatchChecked.app rightBaseChecked

end RSTT.FlatParameters.Derivation.Disjunction
