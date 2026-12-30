import FlatParameters.CutPoint

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Apply the construction under the interval binder, allowing both
the Segal type and the two maps of principal downsets to vary. -/

def pointwise (a b e m t : Form) :=
  all a fun i => condition a b e m (app t i)

def sectionsAt (a m t : Form) :=
  all a fun i => arr (segment a m i) (app t i)

def compatible (a b m v d f g : Form) :=
  all a fun i => matchAt a b m v d i (app f i) (app g i)

def familyArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frameArgs bind fun a b e m s v w r d n =>
  bind (assoc a m) fun h => bind (comm a m) fun cm => bind (comm a n) fun cn =>
  bind (absorb a m n) fun ab => bind (topMeet a e m) fun mh =>
  bind (packing a b e m v w r d n) fun rule =>
  bind (arr a (U 0)) fun t => bind (pointwise a b e m t) fun seg =>
  bind (sectionsAt a m t) fun f => bind (sectionsAt a m t) fun g =>
  bind (compatible a b m v d f g) (body a b e m s v w r d n h cm cn ab mh rule t seg f g)

def inFamily :=
  lam zeroType fun left => lam oneType fun right => lam joinType fun top =>
  lam atIndexType fun fill =>
  familyArgs lam fun a b e m s v w r d n h cm cn ab mh rule t seg f g p =>
  lam a fun i =>
    let law := fun k => two (six (six k a m n h d r) cm cn ab b e v) mh i
    let body := six (six fill a b e m s v) w r d n (cut a m h d) i
    let instantiated := six body (law left) (law right) (law top) (app t i) (app seg i) (app f i)
    three instantiated (app g i) (app p i) rule

def familyType := familyArgs all fun a b e m _ v w _ d _ h _ _ _ _ _ t _ f g _ =>
  all a fun i =>
    let restrict := fun k => atCut a (cut a m h d) i (app k i)
    output a b e m v w d (app t i) (restrict f) (restrict g) i

def familyInputs := arr zeroType (arr oneType (arr joinType (arr atIndexType familyType)))

theorem familyChecked : Every .empty (inFamily 0) (familyInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def family := evaluate (evaluate (inFamily 0) zeroOp oneOp) joinOp (indexOp 0)

theorem familyReady : Every .empty family (familyType 0) :=
  (((familyChecked.app zeroReady).app oneReady).app joinReady).app indexReady

end RSTT.FlatParameters.Derivation.CutComposition
