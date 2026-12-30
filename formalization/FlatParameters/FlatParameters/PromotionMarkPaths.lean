import FlatParameters.PromotionDiagonal

/-! Evaluation of a section along a line with two specified markings.
Both the line and the evaluation parameter may change. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 25000
set_option maxHeartbeats 4800000

def markings (bind : Disjunction.Binder) (b l r z : Form) (f : Form → Form → Form) :=
  bind (eq b (app l b)) fun p => bind (eq (app l r) z) (f p)

def valueType (a b u : Form) :=
  all (arr a a) fun l => all a fun r => all a fun z =>
    markings all b l r z fun _ _ => app u z

def compared (b t z l r l' r' : Form) :=
  markings all b l r z fun p q => markings all b l' r' z fun p' q' =>
    eq (five t l r z p q) (five t l' r' z p' q')

def along (a b t z l r l' : Form) :=
  all a fun r' => arr (eq r r') (compared b t z l r l' r')

def args (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind (Relative.isSet a) fun s =>
  bind (arr a (U 0)) fun u => bind (valueType a b u) fun t =>
  bind a fun z => bind (arr a a) fun l => bind a (k a b s u t z l)

def reflex := args lam fun _ b s u t z l r =>
  markings lam b l r z fun p q => markings lam b l r z fun p' q' =>
    let move := three t l r z
    let w := lam (eq b (app l b)) fun i => two move i q
    chain 0 (app u z) (two move p q) (two move p' q) (two move p' q')
      (ap w (four s b (app l b) p p')) (ap (app move p') (four s (app l r) z q q'))
def reflexType := args all fun _ b _ _ t z l r => compared b t z l r l r

theorem reflexChecked : Every .empty (reflex 0) (reflexType 0) :=
  validate (by unfold accepts; decide +kernel)

def full := lam reflexType fun same =>
  args lam fun a b s u t z l r =>
    let i := app (six same a b s u t z) l
    let e := lam a fun v => lam (eq r v) fun _ => compared b t z l r l v
    let k := lam a fun v => lam (eq r v) (induction 0 a r e (app i r) v)
    let g := arr a a
    let d := lam g fun j => lam (eq l j) fun _ => along a b t z l r j
    lam g fun j => lam (eq l j) (induction 0 g l d k j)
def fullType := args all fun a b _ _ t z l r =>
  all (arr a a) fun j => arr (eq l j) (along a b t z l r j)

theorem fullChecked : Every .empty (full 0) (arr reflexType fullType 0) :=
  validate (by unfold accepts; decide +kernel)

def change := app full reflex
theorem changeReady : Every .empty (change 0) (fullType 0) :=
  fullChecked.app reflexChecked

end RSTT.FlatParameters.Derivation.Promotion.Corners
