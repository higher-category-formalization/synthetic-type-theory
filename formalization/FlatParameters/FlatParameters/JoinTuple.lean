import FlatParameters.JoinCone

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Transfer a property of a dependent triple along the equivalence
which produces the triples. -/

def total (u v w : Form) := sum u fun i => sum v fun j => two w i j
def entry (u v w i j k : Form) := pair (total u v w) i (pair (sum v (two w i)) j k)

def index (b : Disjunction.Binder) (u v w : Form)
    (body : Form → Form → Form → Form) :=
  b u fun i => b v fun j => b (two w i j) (body i j)

def triples (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  b (U 0) fun a => b (U 0) fun u => b (U 0) fun v => b (arr u (arr v (U 0))) fun w =>
  b (arr a u) fun l => b (arr a v) fun r => b (all a fun z => two w (app l z) (app r z)) fun e =>
  let f := lam a fun z => entry u v w (app l z) (app r z) (app e z)
  b (isEquiv a (total u v w) f) fun s =>
  b (index all u v w fun _ _ _ => U 0) (body a u v w l r e s)

def tripleTerm :=
  lam descentType fun d =>
  triples lam fun a u v w l r e s m =>
  lam (all a fun z => three m (app l z) (app r z) (app e z)) fun h =>
  index lam u v w fun i j k =>
    let f := lam a fun z => entry u v w (app l z) (app r z) (app e z)
    let b := lam (total u v w) fun t => three m (fst t) (fst (snd t)) (snd (snd t))
    two (five d a (total u v w) f s b) h (entry u v w i j k)

def tripleType := triples all fun a u v w l r e _ m =>
  arr (all a fun z => three m (app l z) (app r z) (app e z))
    (index all u v w (three m))

theorem tripleChecked : Every .empty (tripleTerm 0) (arr descentType tripleType 0) :=
  validate (by unfold accepts; decide +kernel)

def triple := app tripleTerm descent
theorem tripleReady : Every .empty (triple 0) (tripleType 0) :=
  tripleChecked.app descentChecked

end RSTT.FlatParameters.Derivation.Seam
