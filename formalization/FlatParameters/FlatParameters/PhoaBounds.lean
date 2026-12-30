import FlatParameters.GluingInnerCut

/-! # The unary horn estimate from unary normal form

The equality in the normal form is pointwise. Even endpoint
monotonicity need not be passed separately to this derivation.
-/

namespace RSTT.FlatParameters.Derivation.GluingHorn.Phoa
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 28000
set_option maxHeartbeats 5600000

def interpolate (m n x y i : Form) := two n x (two m y i)
def equation (a b e m n f : Form) := all a fun i =>
  eq (app f i) (interpolate m n (app f b) (app f e) i)
def normalAt (a b e m n : Form) := all (arr a a) (equation a b e m n)
def normal := normalAt I lo hi meet join

def assoc (a n : Form) := all a fun x => all a fun y => all a fun z =>
  eq (two n (two n x y) z) (two n x (two n y z))

def cap (a m n : Form) := all a fun x => all a fun y => all a fun i =>
  arr (eq (two n x y) y) (twoBounds m i (interpolate m n x y i) y)

def capType := all (U 0) fun a => all (op a) fun m => all (op a) fun n =>
  arr (symmetric a n) (arr (assoc a n) (arr (absorbs a n m)
    (arr (absorbs a m n) (cap a m n))))

def capTerm := lam (U 0) fun a => lam (op a) fun m => lam (op a) fun n =>
  lam (symmetric a n) fun c => lam (assoc a n) fun r =>
  lam (absorbs a n m) fun u => lam (absorbs a m n) fun v =>
  lam a fun x => lam a fun y => lam a fun i => lam (eq (two n x y) y) fun h =>
    let t := two m y i
    let z := two n x t
    let low := chain 0 a (two m t z) (two m t (two n t x)) t
      (ap (app m t) (two c x t)) (two v t x)
    let l := chain 0 a (two n t y) (two n y t) y (two c t y) (two u y i)
    let w := carry 0 a (lam a fun u => eq (two n x u) y) y h (two n t y) (back 0 a (two n t y) y l)
    let j := chain 0 a (two n z y) (two n x (two n t y)) y (three r x t y) w
    let high := carry 0 a (lam a (ord m z)) (two n z y) (two v z y) y j
    pair (twoBounds m i z y) low high

theorem capChecked : Every .empty (capTerm 0) (capType 0) :=
  validate (by unfold accepts; decide +kernel)

def deriveType := all (U 0) fun a => all a fun b => all a fun e =>
  all (op a) fun m => all (op a) fun n =>
  arr (upperBound a e m) (arr (cap a m n)
    (arr (normalAt a b e m n) (endpoint a e m)))

def deriveTerm := lam (U 0) fun a => lam a fun b => lam a fun e =>
  lam (op a) fun m => lam (op a) fun n =>
  lam (upperBound a e m) fun h => lam (cap a m n) fun g =>
  lam (normalAt a b e m n) fun p => lam (arr a a) fun f => lam a fun i =>
    let x := app f b
    let y := app f e
    let z := interpolate m n x y i
    let q := interpolate m n x y e
    let t := chain 0 a y q (two n x y) (two p f e) (ap (app n x) (app h y))
    let k := four g x y i (back 0 a y (two n x y) t)
    carry 0 a (lam a fun u => twoBounds m i u y) z k (app f i) (back 0 a (app f i) z (two p f i))

theorem deriveChecked : Every .empty (deriveTerm 0) (deriveType 0) :=
  validate (by unfold accepts; decide +kernel)

def capI := Expr.two .app (evaluate (evaluate (evaluate (capTerm 0) (I 0) (meet 0))
  (join 0) (.basic .joinComm)) (.basic .joinAssoc) (.basic .joinAbsorb)) (.basic .meetAbsorb)

theorem capTyped (Γ : Env) : Judges Γ capI (cap I meet join 0) := by
  have h : Judges Γ (capTerm 0) (capType 0) := capChecked.closed 0 Γ
  have s := (((h.app (.basic .interval)).app (.basic .meet)).app (.basic .join)).app (.basic .joinComm)
  exact ((s.app (.basic .joinAssoc)).app (.basic .joinAbsorb)).app (.basic .meetAbsorb)

def derive := Expr.two .app (evaluate (evaluate (evaluate (deriveTerm 0) (I 0) (lo 0)) (hi 0)
  (meet 0)) (join 0) (.basic .leTop)) capI

theorem deriveTyped (Γ : Env) : Judges Γ derive (arr normal GluingHorn.unary 0) := by
  have h : Judges Γ (deriveTerm 0) (deriveType 0) := deriveChecked.closed 0 Γ
  have s := (((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  exact ((s.app (.basic .join)).app (.basic .leTop)).app (capTyped Γ)

def ofNormal (v : Expr) := Expr.two .app derive v

theorem unaryOfNormal {Γ : Env} {v : Expr} (hv : Judges Γ v (normal 0)) :
    Judges Γ (ofNormal v) (GluingHorn.unary 0) := (deriveTyped Γ).app hv

theorem innerCutOfNormal {Γ : Env} {v : Expr} (hv : Judges Γ v (normal 0)) :
    Judges Γ (cutSquare (ofNormal v)) (innerCut 0) :=
  cutSquareTyped (unaryOfNormal hv)

end RSTT.FlatParameters.Derivation.GluingHorn.Phoa
