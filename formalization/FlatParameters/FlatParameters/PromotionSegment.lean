import FlatParameters.PromotionTransport

/-! Transport from the diagonal vertex (j,j) to (i,j) on each
horizontal segment. The degeneracy at i = j is witnessed internally. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def fromPoint (a b m n : Form) :=
  all a fun i => all a fun j => eq (app (line a m n i j) b) j
def toPoint (a e m n : Form) :=
  all a fun i => all a fun j => arr (ord m j i) (eq (app (line a m n i j) e) i)
def move (a b e m n l k d t : Form) :=
  lam a fun i => lam a fun j => lam (ord m j i) fun p => lam (two d j j) fun x =>
    let y := line a m n i j
    let q := back 0 a (app y b) j (two l i j)
    transport a b e d t i j y q (three k i j p) x

def curveData (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (op a) fun m => bind (op a) fun n => bind (reflexive a m) fun r =>
  bind (Relative.Lattice.absorb a n m) fun z => bind (Relative.isSet a) fun s =>
  bind (fromPoint a b m n) fun l => bind (toPoint a e m n) fun k =>
  bind (domain a) fun d => bind (across a b e d) fun t =>
  bind (constantLaw a d t) (body a b e m n r z s l k d t)

def segmentOp := curveData lam fun a b e m n _ _ _ l k d t _ =>
  move a b e m n l k d t
def segmentType := curveData all fun a _ _ m _ _ _ _ _ _ d _ _ => liftData a m d

def constantOp := lam stationaryType fun unit =>
  curveData lam fun a b e m n r z s l k d t u =>
  lam a fun j => lam (two d j j) fun x =>
    let y := line a m n j j
    let q := back 0 a (app y b) j (two l j j)
    let f := three (six unit a b e d t s) u j x
    four f y (app z j) q (three k j j (app r j))
def expandedType := curveData all fun a b e m n r _ _ l k d t _ =>
  all a fun j => all (two d j j) fun x =>
    let y := line a m n j j
    let q := back 0 a (app y b) j (two l j j)
    three (normalizeFamily a b e d t j x) y q (three k j j (app r j))
def constantType := curveData all fun a b e m n r _ _ l k d t _ =>
  returns a d r (move a b e m n l k d t)

theorem segmentChecked : Every .empty (segmentOp 0) (segmentType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem constantChecked : Every .empty (constantOp 0) (arr stationaryType expandedType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem normalizedTyped : Every .empty (constantType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem constantBeta : Conv (expandedType 0) (constantType 0) := by
  iterate 15 apply Conv.bind (.refl _)
  exact ((conversion _ _ 45).get (by decide +kernel)).down

def unitOp := Expr.two .app (constantOp 0) stationaryOp
theorem unitReady : Every .empty unitOp (constantType 0) :=
  (constantChecked.app stationaryReady).conv normalizedTyped constantBeta

end RSTT.FlatParameters.Derivation.Promotion.Geometry
