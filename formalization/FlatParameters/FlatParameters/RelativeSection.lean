import FlatParameters.RelativeReorder

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Recover an actual dependent section on the horn. -/

def atHorn (a b e m i j q w : Form) :=
  pair (shape a b e m) (Horn.atPoint a m i j q) w
def onHorn (a b e m d : Form) := all (shape a b e m) fun z => app d (fst z)
def sectionBeta (a b e m c f : Form) :=
  all a fun i => all a fun j => all (ord m j i) fun q => all (cut b e i j) fun w =>
    eq (app f (atHorn a b e m i j q w)) (four c i j w q)
def atCoordinates (a b e m d c : Form) :=
  sum (onHorn a b e m d) (sectionBeta a b e m c)

def sectionTerm :=
  reorderArgs lam fun a b e m d c =>
  lam (reordered a b e m d c) fun z =>
    let k := fst z
    let f := lam (shape a b e m) fun v => two k (fst v) (snd v)
    let p := lam a fun i => lam a fun j => lam (ord m j i) fun q =>
      lam (cut b e i j) fun w =>
        let t := arr (cut b e i j) (app d (Horn.atPoint a m i j q))
        ap (lam t fun g => app g w) (three (snd z) i j q)
    pair (atCoordinates a b e m d c) f p

def sectionType := reorderArgs all fun a b e m d c =>
  arr (reordered a b e m d c) (atCoordinates a b e m d c)

theorem sectionChecked : Every .empty (sectionTerm 0) (sectionType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative
