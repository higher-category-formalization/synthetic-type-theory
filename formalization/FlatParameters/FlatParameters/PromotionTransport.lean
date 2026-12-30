import FlatParameters.PromotionMarkings

/-! Horizontal transport in a square. It is required to compute only
on constant lines, at the corresponding diagonal vertex. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000

def across (a b e d : Form) :=
  all a fun j => all (arr a a) fun l => arr (two d (app l b) j) (two d (app l e) j)
def constantLaw (a d t : Form) :=
  all a fun j => all (two d j j) fun x => eq (three t j (constLine a j) x) x

def transport (a b e d t i j l p q x : Form) :=
  let row := lam a fun r => two d r j
  let z := carry 0 a row j x (app l b) p
  carry 0 a row (app l e) (three t j l z) i q

def variables (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (domain a) fun d => bind (across a b e d) fun t =>
  bind (Relative.isSet a) fun s => bind (constantLaw a d t) fun u =>
  bind a (k a b e d t s u)

def normalizeFamily (a b e d t j x : Form) :=
  lam (arr a a) fun l => ends lam b e j l fun p q =>
    eq (transport a b e d t j j l p q x) x
def basedType := variables all fun a b e d t _ _ j =>
  all (two d j j) fun x => baseCase a j (normalizeFamily a b e d t j x)

def byRefl := variables lam fun _ _ _ d _ _ u j =>
  lam (two d j j) fun x => two u j x

theorem byReflChecked : Every .empty (byRefl 0) (basedType 0) :=
  validate (by unfold accepts; decide +kernel)

def stationary := lam markType fun restore => lam basedType fun unit =>
  variables lam fun a b e d t s u j =>
    lam (two d j j) fun x =>
    let v := two (six unit a b e d t s) u j
    app (six restore a b e j s (normalizeFamily a b e d t j x)) (app v x)

def stationaryType := variables all fun a b e d t _ _ j =>
  all (two d j j) fun x => all (arr a a) fun l =>
  arr (all a fun i => eq (app l i) j)
    (allCases b e j (normalizeFamily a b e d t j x) l)
def stationaryArgs := arr markType (arr basedType stationaryType)

theorem stationaryChecked : Every .empty (stationary 0) (stationaryArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def stationaryOp := evaluate (stationary 0) markOp (byRefl 0)
theorem stationaryReady : Every .empty stationaryOp (stationaryType 0) :=
  (stationaryChecked.app markReady).app byReflChecked

end RSTT.FlatParameters.Derivation.Promotion.Geometry
