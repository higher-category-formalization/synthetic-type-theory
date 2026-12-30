import FlatParameters.PromotionFaces

/-! Cancel restriction to the horn between two specified dependent
triangles. This only uses innerness for the second projection. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Diagonal
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

def reflect := lam Relative.eqIndType fun lift =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f =>
  lam (isEquiv a b f) fun h => lam a fun x => lam a fun y => lam (eq (app f x) (app f y)) fun p =>
    let d := lam a fun z => lam (Relative.atImage f y z) fun _ => eq z y
    three (six lift a b f h y d) (refl y) x p
def reflectType := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  arr (isEquiv a b f) (all a fun x => all a fun y => arr (eq (app f x) (app f y)) (eq x y))

theorem reflectChecked : Every .empty (reflect 0) (arr Relative.eqIndType reflectType 0) :=
  validate (by unfold accepts; decide +kernel)

def ord2 (z : Form) := fst (snd z)
def source (a m u : Form) := all (tri a m) fun z => app u (ord2 z)
def family (a b e m u : Form) := lam (shape a b e m) fun z => app u (ord2 (fst z))
def target (a b e m u : Form) := all (shape a b e m) fun z => app u (ord2 (fst z))
def projection (a b e m u : Form) :=
  lam (source a m u) fun w => lam (shape a b e m) fun z => app w (fst z)
def required (a b e m u : Form) :=
  isEquiv (source a m u) (target a b e m u) (projection a b e m u)

def inSquare (a m f : Form) := lam (tri a m) fun z => two f (fst z) (ord2 z)
def atEnd (a e m f : Form) := lam (tri a m) fun z => two f e (ord2 z)

def problem (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (Geometry.op a) fun m => bind (arr a (U 0)) fun u =>
  bind (required a b e m u) fun h => bind (square a u) fun f =>
  bind (onFrame a b e f) (k a b e m u h f)

def liftTerm := lam reflectType fun inj => lam GluingHorn.fe fun ext =>
  problem lam fun a b e m u h f p =>
    let src := source a m u
    let tgt := target a b e m u
    let r := projection a b e m u
    let l := inSquare a m f
    let z := atEnd a e m f
    let q := lam (shape a b e m) fun i => three p (fst (fst i)) (ord2 (fst i)) (snd i)
    app (six inj src tgt r h l z)
      (five ext (shape a b e m) (family a b e m u) (app r l) (app r z) q)
def liftType := problem all fun a _ e m _ _ f _ =>
  eq (inSquare a m f) (atEnd a e m f)
def liftInputs := arr reflectType (arr GluingHorn.fe liftType)

theorem liftChecked : Every .empty (liftTerm 0) (liftInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def liftOp := evaluate (liftTerm 0) (app reflect Relative.eqInd 0) extProof.read
theorem liftReady : Every .empty liftOp (liftType 0) :=
  (liftChecked.app (reflectChecked.app Relative.eqIndChecked)).app GluingHorn.feTyped

end RSTT.FlatParameters.Derivation.Promotion.Diagonal
