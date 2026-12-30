import FlatParameters.GlueLiftChoose

/-! Pull the two selections along the first component of the input
line. The second component determines the family of zero predicates. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (familyMap rows atEach graph product)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5700000

def pred (i : Form) := arr (arr i (U 0)) (U 0)
def mapType (i : Form) := all (arr i (U 0)) fun d => arr (rows i d) (U 0)
def lineAt (i x f : Form) := lam (arr i x) (mapTo i f)
def atLines (i x s f : Form) := atEach (arr i x) s (lineAt i x f)
def markMap (i m x f g h : Form) :=
  all (arr i x) fun u =>
    let a := mapTo i f u
    let c := mapTo i g u
    preserves i a (mapTo i h u) (app m a) (app m c)
def projections (i v : Form) := lam i fun j => fst (app v j)
def ordinate (i v : Form) := lam i fun j => snd (app v j)

def decoratedOn (i b m x f g h : Form) :=
  all (arr i (product x i)) fun v =>
    let u := projections i v
    let a := mapTo i f u
    let c := mapTo i g u
    result i b a c (mapTo i h u) (app m a) (app m c) (zeros i b (ordinate i v))

def decode (i b m l : Form) := all (arr i (U 0)) fun a => arr (app l a) (select i b a (app m a))
def identify (i b m o : Form) := all (arr i (U 0)) fun a => arr (app o a) (unique i b a (app m a))
def gatesAt (i b s : Form) := all (arr i i) fun k => access i b (zeros i b k) s

def lineArgs (n : Nat) (i m s l o : Form) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  RelativeGluing.graph n bind fun x f g h =>
    bind (atEach x s f) fun a => bind (atEach x s g) fun c =>
    bind (atLines i x l f) fun u => bind (atLines i x l g) fun v =>
    bind (atLines i x o g) fun d => bind (markMap i m x f g h) (body x f g h a c u v d)

def universal (n : Nat) (i b m s l o : Form) :=
  lineArgs n i m s l o all fun x f g h _ _ _ _ _ _ => decoratedOn i b m x f g h

def bindTests (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind (mapType i) fun m =>
  bind (arr (U 0) (U 0)) fun s => bind (pred i) fun l => bind (pred i) (body i b m s l)

def lineType (n : Nat) := bindTests all fun i b m s l o =>
  arr (decode i b m l) (arr (identify i b m o) (arr (selection s)
    (arr (gatesAt i b s) (universal n i b m s l o))))

def liftLines (n : Nat) := bindTests lam fun i b m s l o =>
  lam (decode i b m l) fun get => lam (identify i b m o) fun un =>
  lam (selection s) fun ch => lam (gatesAt i b s) fun gate =>
  lineArgs n i m s l o lam fun x f g h sf sg a c d keep =>
  lam (arr i (product x i)) fun v =>
    let u := projections i v
    let f' := mapTo i f u
    let g' := mapTo i g u
    let k := ordinate i v
    let t := six ch i b f' g' (mapTo i h u) (app m f')
    let j := five t (app m g') (zeros i b k) (app gate k) (mapTo i sf u) (mapTo i sg u)
    four j (two get f' (app a u)) (app keep u) (two un g' (app d u)) (two get g' (app c u))

theorem linesSmall : Every .empty (liftLines 0 0) (lineType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem linesLarge : Every .empty (liftLines 1 0) (lineType 1 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GlueLift
