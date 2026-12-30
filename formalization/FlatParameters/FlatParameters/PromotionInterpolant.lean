import FlatParameters.PromotionMiddle

/-! A normalized horizontal transport for every starting point in every row. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def slice (a d j : Form) := lam a fun i => lam a fun _ => two d i j
def action (a t j : Form) := lam a fun _ => app t j
def onRows (a b e m n l k d t : Form) :=
  lam a fun j => move a b e m n l k (slice a d j) (action a t j)
def constants (a d t : Form) :=
  all a fun j => all a fun i => all (two d i j) fun x => eq (three t j (constLine a i) x) x

def rowData (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (op a) fun m => bind (op a) fun n => bind (reflexive a m) fun r =>
  bind (Relative.Lattice.absorb a n m) fun z => bind (Relative.isSet a) fun s =>
  bind (fromPoint a b m n) fun l => bind (toPoint a e m n) fun k =>
  bind (domain a) fun d => bind (across a b e d) fun t =>
  bind (constants a d t) (body a b e m n r z s l k d t)

def constantRows := lam constantType fun h =>
  rowData lam fun a b e m n r z s l k d t u =>
  lam a fun j => app (six (six h a b e m n r) z s l k (slice a d j) (action a t j)) (app u j)
def rawType := rowData all fun a b e m n r _ _ l k d t _ =>
  all a fun j => returns a (slice a d j) r
    (move a b e m n l k (slice a d j) (action a t j))
def finalType := rowData all fun a b e m n r _ _ l k d t _ =>
  stationaryAt a d r (onRows a b e m n l k d t)

theorem rowsChecked : Every .empty (constantRows 0) (arr constantType rawType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rowsTyped : Every .empty (finalType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem rowsBeta : Conv (rawType 0) (finalType 0) := by
  iterate 15 apply Conv.bind (.refl _)
  apply Conv.bind
  · exact ((conversion _ _ 12).get (by decide +kernel)).down
  exact ((conversion _ _ 40).get (by decide +kernel)).down
def rowsOp := Expr.two .app (constantRows 0) unitOp
theorem rowsReady : Every .empty rowsOp (finalType 0) :=
  (rowsChecked.app unitReady).conv rowsTyped rowsBeta

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
