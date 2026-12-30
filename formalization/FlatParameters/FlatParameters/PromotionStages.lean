import FlatParameters.PromotionReduction

/-! Composition through an intermediate point of the segment. The bounds are part of the data. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def stage (m n i j k : Form) := two n j (two m i k)
def lower (a m n : Form) :=
  all a fun i => all a fun j => all a fun k => ord m j (stage m n i j k)
def upper (a m n : Form) :=
  all a fun i => all a fun j => all a fun k => arr (ord m j i) (ord m (stage m n i j k) i)

open Relative.Lattice (comm absorb assoc)

def distributes (a m n : Form) :=
  all a fun i => all a fun j => all a fun k =>
    eq (two m i (two n j k)) (two n (two m i j) (two m i k))
def above := lam (U 0) fun a => lam (op a) fun m => lam (op a) fun n =>
  lam (absorb a m n) fun u => lam a fun i => lam a fun j => lam a fun k =>
    two u j (two m i k)
def aboveType := all (U 0) fun a => all (op a) fun m => all (op a) fun n =>
  arr (absorb a m n) (lower a m n)
def combine := lam (U 0) fun a => lam (op a) fun n =>
  lam a fun x => lam a fun y => lam a fun z => lam a fun w =>
  lam (eq x z) fun h => lam (eq y w) fun g =>
    chain 0 a (two n x y) (two n x w) (two n z w)
      (ap (app n x) g) (ap (lam a fun i => two n i w) h)
def combineType := all (U 0) fun a => all (op a) fun n =>
  all a fun x => all a fun y => all a fun z => all a fun w =>
  arr (eq x z) (arr (eq y w) (eq (two n x y) (two n z w)))
theorem combineChecked : Every .empty (combine 0) (combineType 0) :=
  validate (by unfold accepts; decide +kernel)

def below := lam combineType fun move => lam (U 0) fun a => lam (op a) fun m => lam (op a) fun n =>
  lam (distributes a m n) fun d => lam (assoc a m) fun t =>
  lam (comm a m) fun c => lam (reflexive a m) fun r =>
  lam a fun i => lam a fun j => lam a fun k => lam (ord m j i) fun p =>
    let x := two m i k
    let y := stage m n i j k
    let z := two m i j
    let w := two m i x
    let h := chain 0 a z (two m j i) j (two c i j) p
    let u := ap (lam a fun s => two m s k) (app r i)
    let q := chain 0 a w (two m (two m i i) k) x
      (back 0 a (two m (two m i i) k) w (three t i i k)) u
    let l := two (six move a n z w j x) h q
    chain 0 a (two m y i) (two m i y) y (two c y i)
      (chain 0 a (two m i y) (two n z w) y (three d i j x) l)

def belowType := all (U 0) fun a => all (op a) fun m => all (op a) fun n =>
  arr (distributes a m n) (arr (assoc a m) (arr (comm a m) (arr (reflexive a m) (upper a m n))))

theorem aboveChecked : Every .empty (above 0) (aboveType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem belowChecked : Every .empty (below 0) (arr combineType belowType 0) :=
  validate (by unfold accepts; decide +kernel)

def lowerOp := four above I meet join (constant .meetAbsorb)
def upperOp := app (six (app below combine) I meet join (constant .meetDistrib) (constant .meetAssoc)
  (constant .meetComm)) same

theorem lowerTyped (Γ : Env) : Judges Γ (lowerOp 0) (lower I meet join 0) := by
  have h : Judges Γ (above 0) (aboveType 0) := aboveChecked.closed 0 Γ
  exact (((h.app (.basic .interval)).app (.basic .meet)).app (.basic .join)).app (.basic .meetAbsorb)
theorem upperTyped (Γ : Env) : Judges Γ (upperOp 0) (upper I meet join 0) := by
  have h : Judges Γ (app below combine 0) (belowType 0) :=
    (belowChecked.app combineChecked).closed 0 Γ
  have v := ((h.app (.basic .interval)).app (.basic .meet)).app (.basic .join)
  exact (((v.app (.basic .meetDistrib)).app (.basic .meetAssoc)).app (.basic .meetComm)).app
    (.basic .leSelf)

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
