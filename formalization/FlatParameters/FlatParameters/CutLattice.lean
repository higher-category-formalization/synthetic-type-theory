import FlatParameters.RelativePackage
import FlatParameters.SegmentCut

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Dependent endpoints in a principal downset. The forms for
the segment and its cut are definitionally those of SegmentCut. -/

def segment (a m i : Form) := sum a fun j => ord m j i
def pt (a m i j p : Form) := pair (segment a m i) j p
def bottom (a b m v i : Form) := pt a m i b (app v i)
def endpt (a m d i : Form) := pt a m i i (app d i)
def below (a m s d i j : Form) :=
  chain 0 a (two m (two m j i) i) (two m j (two m i i)) (two m j i)
    (three s j i i) (ap (app m j) (app d i))
def cut (a m s d : Form) := lam a fun j => lam a fun i =>
  pt a m i (two m j i) (below a m s d i j)

def cutType :=
  all (U 0) fun a => all (op a) fun m => arr (assoc a m) (arr (reflexive a m)
    (arr a (all a (segment a m))))
def compareType :=
  all (U 0) fun a => all (op a) fun m => arr (unique a m)
    (all a fun i => all a fun j => all (ord m j i) fun p =>
    all a fun k => arr (eq j k) (all (ord m k i) fun q =>
      eq (pt a m i j p) (pt a m i k q)))

def cutTerm :=
  lam (U 0) fun a => lam (op a) fun m => lam (assoc a m) fun s =>
    lam (reflexive a m) (cut a m s)
theorem cutChecked : Every .empty (cutTerm 0) (cutType 0) := Segment.cutTermTyped
theorem compareChecked : Every .empty (Segment.compare 0).read (compareType 0) :=
  Segment.compareTyped

def lattice (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (op a) fun m => bind (op a) fun n =>
  bind (assoc a m) fun s => bind (reflexive a m) fun d =>
  bind (unique a m) fun r => bind (comm a m) fun cm => bind (comm a n) fun cn =>
  bind (absorb a m n) (body a m n s d r cm cn)

def above :=
  lattice lam fun a m n _ _ _ cm cn ab =>
  lam a fun i => lam a fun j =>
    let u := two n j i
    let v := two n i j
    let p := ap (app m i) (two cn j i)
    chain 0 a (two m u i) (two m i u) i (two cm u i)
      (chain 0 a (two m i u) (two m i v) i p (two ab i j))
def aboveType :=
  lattice all fun a m n _ _ _ _ _ _ => all a fun i => all a fun j =>
    eq (two m (two n j i) i) i

theorem aboveChecked : Every .empty (above 0) (aboveType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.CutComposition
