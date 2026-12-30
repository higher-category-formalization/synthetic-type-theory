import FlatParameters.PromotionPhase

/-! All diagonal vertices are fixed. The remaining vertex evaluates the full segment. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def stationary (a b m k i j : Form) :=
  all (ord m j i) fun p => all a fun y => eq (four k y i j p) (four k b i j p)

def diagonalTerm := lam compareType fun c =>
  faces lam fun a b _ m n _ h l t _ _ d u =>
  lam (Relative.Lattice.absorb a n m) fun v => lam a fun i =>
  lam (ord m i i) fun p => lam a fun y =>
    let z := stage m n i i y
    let w := stage m n i i b
    let q := chain 0 a z i w (two v i y) (back 0 a w i (two v i b))
    let r := four (six c a m h d u i) i z w q
    four r (three l i i y) (four t i i y p) (three l i i b) (four t i i b p)
def diagonalType := faces all fun a b _ m n _ _ l t _ _ _ u =>
  arr (Relative.Lattice.absorb a n m)
    (all a fun i => stationary a b m (phase a m n l t u) i i)

theorem diagonalChecked : Every .empty (diagonalTerm 0) (arr compareType diagonalType 0) :=
  validate (by unfold accepts; decide +kernel)

def throughMiddle (a b e u v w x : Form) :=
  all a fun y => eq (five u e b y (app v y) (app w y)) x
def middleValue (a b e m n : Form) := all a fun y => eq (stage m n e b y) y

def middleTerm := lam compareType fun c =>
  faces lam fun a b e m n _ h l t _ _ d u =>
  lam (lowerBound a b m) fun v => lam (upperBound a e m) fun w =>
  lam (middleValue a b e m n) fun id => lam (two d e b) fun x =>
  lam (throughMiddle a b e u v w x) fun q =>
  lam (ord m b e) fun p => lam a fun y =>
    let point := fun i => five u e b (stage m n e b i) (three l e b i) (four t e b i p)
    let out := fun i =>
      let j := four (six c a m h d u e) b (stage m n e b i) i (app id i)
      let k := four j (three l e b i) (four t e b i p) (app v i) (app w i)
      chain 0 (two d e b) (point i) (five u e b i (app v i) (app w i)) x k (app q i)
    chain 0 (two d e b) (point y) x (point b) (out y)
      (back 0 (two d e b) (point b) x (out b))

def middleType := faces all fun a b e m n _ _ l t _ _ d u =>
  all (lowerBound a b m) fun v => all (upperBound a e m) fun w =>
  arr (middleValue a b e m n) (all (two d e b) fun x =>
    arr (throughMiddle a b e u v w x)
      (stationary a b m (phase a m n l t u) e b))

def unitTerm := lam (U 0) fun a => lam a fun b => lam a fun e =>
  lam (op a) fun m => lam (op a) fun n =>
  lam (Relative.Lattice.bottomJoin a b n) fun l =>
  lam (Relative.Lattice.topMeet a e m) fun h =>
  lam a fun y => chain 0 a (stage m n e b y) (two m e y) y (app l (two m e y)) (app h y)
def unitType := all (U 0) fun a => all a fun b => all a fun e =>
  all (op a) fun m => all (op a) fun n =>
  arr (Relative.Lattice.bottomJoin a b n)
    (arr (Relative.Lattice.topMeet a e m) (middleValue a b e m n))

theorem middleChecked : Every .empty (middleTerm 0) (arr compareType middleType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem unitChecked : Every .empty (unitTerm 0) (unitType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
