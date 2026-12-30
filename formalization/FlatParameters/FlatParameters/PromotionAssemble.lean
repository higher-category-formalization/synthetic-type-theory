import FlatParameters.PromotionExtension
import FlatParameters.PromotionSegment

/-! The endpoint calculations and the extension calculation use the
same chosen transport, even when the order witness varies. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def markedAt (i b v d t : Form) :=
  let f := canonical i b d v t
  all (two d b b) fun x => eq (app (app f x) b) x
def satisfies (i b m v r h d t : Form) :=
  let a := two d b b
  let g := edge i (diagonal i d)
  let k := eval i (bottom i b d) b
  let l := eval i (diagonal i d) b
  let f := canonical i b d v t
  all a fun x => all g fun w => all (eq (app k (app f x)) (app l w)) fun p =>
    eq (app (restrict i b m v r h d) (realize i m t w)) (frame i b d (app f x) w p)

def bounds (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (op a) fun m => bind (op a) fun n => bind (lowerBound a b m) fun v =>
  bind (reflexive a m) fun r => bind (unique a m) fun h =>
  bind (fromPoint a b m n) fun l => bind (toPoint a e m n) (k a b e m n v r h l)

def transportData (bind : Disjunction.Binder) (a b e : Form) (op : Form → Form → Form → Form) :=
  bind (domain a) fun d => bind (across a b e d) fun t =>
  bind (constantLaw a d t) (op d t)
def forUnit (a b e m n r l k : Form) := transportData all a b e fun d t _ =>
  returns a d r (move a b e m n l k d t)

def withMatrix (bind : Disjunction.Binder) (a m r : Form)
    (op : Form → Form → Form → Form) :=
  bind (domain a) fun d => bind (liftData a m d) fun t => bind (returns a d r t) (op d t)
def firstCase (a b m v r : Form) :=
  withMatrix all a m r fun d t _ => markedAt a b v d t
def secondCase (a b m v r h : Form) :=
  withMatrix all a m r fun d t _ => satisfies a b m v r h d t

def firstTerm := bounds lam fun a b e m n v r _ l k =>
  lam (forUnit a b e m n r l k) fun unit => lam (firstCase a b m v r) fun solve =>
  transportData lam a b e fun d t u =>
    three solve d (move a b e m n l k d t) (three unit d t u)
def firstSpec := bounds all fun a b e m n v r _ l k =>
  arr (forUnit a b e m n r l k) (arr (firstCase a b m v r)
    (transportData all a b e fun d t _ => markedAt a b v d (move a b e m n l k d t)))

def testType (a m : Form) :=
  all (domain a) fun d => arr (liftData a m d) (U 0)
def secondTerm := bounds lam fun a b e m n _ r _ l k =>
  lam (forUnit a b e m n r l k) fun unit =>
  lam (testType a m) fun test =>
  lam (withMatrix all a m r fun d t _ => two test d t) fun solve =>
  transportData lam a b e fun d t u =>
    three solve d (move a b e m n l k d t) (three unit d t u)

def other (a b e m n r l k test : Form) :=
  arr (withMatrix all a m r fun d t _ => two test d t)
    (transportData all a b e fun d t _ => two test d (move a b e m n l k d t))
def secondSpec := bounds all fun a b e m n _ r _ l k =>
  arr (forUnit a b e m n r l k)
    (all (testType a m) (other a b e m n r l k))

theorem firstChecked : Every .empty (firstTerm 0) (firstSpec 0) :=
  validate (by unfold accepts; decide +kernel)
theorem secondChecked : Every .empty (secondTerm 0) (secondSpec 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Geometry
