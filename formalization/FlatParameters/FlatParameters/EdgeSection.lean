import FlatParameters.EdgeNormal

/-! Two sections of the same height map give equivalent local-edge
conditions when both marked restrictions are equivalences. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Matching (iffT)
open Promotion.DiagramTest (P pTyped)

def correspond := all (U 0) fun a => all (U 0) fun b => all (U 0) fun c =>
  arr (iffT a c) (arr (iffT b c) (iffT a b))
def correspondBody := lam (U 0) fun a => lam (U 0) fun b => lam (U 0) fun c =>
  lam (iffT a c) fun h => lam (iffT b c) fun k =>
    pair (iffT a b) (lam a fun x => app (snd k) (app (fst h) x))
      (lam b fun y => app (snd h) (app (fst k) y))
theorem correspondChecked : Every .empty (correspondBody 0) (correspond 0) :=
  validate (by unfold accepts; decide +kernel)

def onEdge (i j p d t : Form) := two p (slice i j d) (slice i j t)
def unit (i j v : Form) := eq (slice i j v) (lam i id)
def testFamily (i : Form) := all (U 0) fun b => arr (arr i b) (arr (arr b i)
  (all (arrow b) fun d => arr (rows b d) (U 0)))
def tests (_i o b j v d t : Form) := five o b j v d t
def along (i o q : Form) := all (U 0) fun b => all (arr i b) fun j =>
  all (arrow b) fun d => all (rows b d) fun t => all (arr b i) fun v =>
  arr (tests i o b j v d t) (result i b j d t v q)
def compareSection (i o p q : Form) :=
  all (U 0) fun b => all (arr b i) fun v => all (arr i b) fun j =>
  arr (unit i j v) (all (arrow b) fun d => all (rows b d) fun t =>
    arr (tests i o b j v d t) (iffT (onEdge i j p d t) (four q b v d t)))
def compareBody := lam correspond fun cmp => lam (U 0) fun i => lam (testFamily i) fun o =>
  lam (preds i) fun p => lam (question i) fun q =>
  lam (trivial i p q) fun atId => lam (along i o q) fun move =>
  lam (U 0) fun b => lam (arr b i) fun v => lam (arr i b) fun j =>
  lam (unit i j v) fun e => lam (arrow b) fun d => lam (rows b d) fun t =>
  lam (tests i o b j v d t) fun h =>
    let s := slice i j d
    let f := slice i j t
    let c := lam (arr i i) fun w => iffT (four q b v d t) (four q i w s f)
    let u := app (five move b j d t v) h
    let k := carry 0 (arr i i) c (slice i j v) u (lam i id) e
    five cmp (two p s f) (four q b v d t) (four q i (lam i id) s f) (two atId s f) k
def compareArgs := all (U 0) fun i => all (testFamily i) fun o =>
  all (preds i) fun p => all (question i) fun q =>
  arr (trivial i p q) (arr (along i o q) (compareSection i o p q))
theorem compareChecked : Every .empty (compareBody 0) (arr correspond compareArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def compareStart := Expr.two .app (compareBody 0) (correspondBody 0)
theorem compareReady : Every .empty compareStart (compareArgs 0) :=
  compareChecked.app correspondChecked

def compareSections (i o p : Form) :=
  all (U 0) fun b => all (arr b i) fun v => all (arr i b) fun j => all (arr i b) fun k =>
  arr (unit i j v) (arr (unit i k v) (all (arrow b) fun d => all (rows b d) fun t =>
    arr (tests i o b j v d t) (arr (tests i o b k v d t)
      (iffT (onEdge i j p d t) (onEdge i k p d t)))))
def compareTwo := lam correspond fun cmp => lam (U 0) fun i => lam (testFamily i) fun o =>
  lam (preds i) fun p => lam (question i) fun q => lam (compareSection i o p q) fun c =>
  lam (U 0) fun b => lam (arr b i) fun v => lam (arr i b) fun j => lam (arr i b) fun k =>
  lam (unit i j v) fun e => lam (unit i k v) fun l =>
  lam (arrow b) fun d => lam (rows b d) fun t =>
  lam (tests i o b j v d t) fun h => lam (tests i o b k v d t) fun w =>
    five cmp (onEdge i j p d t) (onEdge i k p d t) (four q b v d t)
      (app (six c b v j e d t) h) (app (six c b v k l d t) w)
def compareTwoArgs := all (U 0) fun i => all (testFamily i) fun o =>
  all (preds i) fun p => all (question i) fun q =>
  arr (compareSection i o p q) (compareSections i o p)
theorem compareTwoChecked : Every .empty (compareTwo 0) (arr correspond compareTwoArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def compareEnd := Expr.two .app (compareTwo 0) (correspondBody 0)
theorem compareEndReady : Every .empty compareEnd (compareTwoArgs 0) :=
  compareTwoChecked.app correspondChecked

end RSTT.FlatParameters.Derivation.EdgeComposition
