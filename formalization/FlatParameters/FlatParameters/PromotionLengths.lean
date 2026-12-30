import FlatParameters.PromotionAxes

/-! The same curves used in the outer horn extension supply both parameterizations. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

open Relative.Lattice (comm absorb bottomJoin)

def initial (a b m n : Form) := lam a fun i => line a m n i b

def frame (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (op a) fun m => bind (op a) (k a b e m)

def entry := frame lam fun a b _ m n => lam (fromPoint a b m n) fun p =>
  lam a fun j => back 0 a (app (line a m n j b) b) b (two p j b)
def exit := frame lam fun a b e m n => lam (toPoint a e m n) fun q =>
  lam (lowerBound a b m) fun l => lam a fun i => three q i b (app l i)

def entryType := frame all fun a b _ m n =>
  arr (fromPoint a b m n) (beginAt a b (initial a b m n))
def exitType := frame all fun a b e m n =>
  arr (toPoint a e m n) (arr (lowerBound a b m) (endAt a e (initial a b m n)))

theorem entryChecked : Every .empty (entry 0) (entryType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem exitChecked : Every .empty (exit 0) (exitType 0) :=
  validate (by unfold accepts; decide +kernel)

def bounds (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m n => bind (comm a m) fun r => bind (comm a n) fun s =>
  bind (absorb a m n) fun t => bind (bottomJoin a b n) (k a b e m n r s t)

def clamped (a m n s t i j : Form) :=
  chain 0 a (two m j (two n i j)) (two m j (two n j i)) j (ap (app m j) (two s i j)) (two t j i)

def atFirst := bounds lam fun a b _ m n r s t w => lam a fun i => lam a fun j =>
  let ij := two n i j
  let v := clamped a m n s t i j
  let h := chain 0 a (two m ij j) (two m j ij) j (two r ij j) v
  let y := two m ij j
  chain 0 a (two n b y) y j (app w y) h

def atLast := bounds lam fun a b _ m n _ s t w => lam a fun i => lam a fun j =>
  let ij := two n i j
  let v := clamped a m n s t i j
  let y := two m j ij
  chain 0 a (two n b y) y j (app w y) v

def firstType := bounds all fun a b _ m n _ _ _ _ => first a (initial a b m n) n
def lastType := bounds all fun a b _ m n _ _ _ _ => last a (initial a b m n) n

theorem firstChecked : Every .empty (atFirst 0) (firstType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem lastChecked : Every .empty (atLast 0) (lastType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Corners
