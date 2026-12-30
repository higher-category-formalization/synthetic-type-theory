import FlatParameters.Glue36Passage

/-! Factor a shift through either endpoint of any reparametrized vertical
line. Specialize to the meet with a variable point. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Passage

def pathAt (i b e a h : Form) := lam (arr i i) fun l =>
  lam (app a (app l b)) fun z => app (fst (two h l z)) e
def course (i b e a g h : Form) :=
  all (arr i i) fun l => all i fun y => all (eq b (app l b)) fun p => all (eq (app l e) y) fun q =>
    all (app a b) fun z =>
      eq (two g b z) (two g y (move i b e a (pathAt i b e a h) b y l p q z))
def motion (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (GlueLift.mapType i) fun m =>
  k (arrow i) fun a => k (shiftType i e a) fun g => k (all (arr i i) (offer i b m a)) fun h =>
  k (target i e m a) fun s => k (all (arr i i) (marked i e m a g)) (body i b e m a g h s)
def natural := motion all fun i b e _ a g h _ _ => course i b e a g h
def run := lam pathRule fun act => lam pushed fun keep =>
  motion lam fun i b e m a g h s v =>
    lam (arr i i) fun l => lam i fun y => lam (eq b (app l b)) fun p => lam (eq (app l e) y) fun q =>
      lam (app a b) fun z =>
        let u := carry 0 i a b z (app l b) p
        let t := app (fst (two h l u)) e
        let r := four act i e a g
        let k := four r b z (app l b) p
        let w := five (six keep i b e m a g) s l (app h l) (app v l) u
        let j := four r (app l e) t y q
        let d := app a e
        let c := two g (app l b) u
        let f := two g (app l e) t
        let dest := two g y (carry 0 i a (app l e) t y q)
        chain 0 d (two g b z) c dest k (chain 0 d c f dest w j)
def inputs := arr pathRule (arr pushed natural)

theorem checked : Every .empty (run 0) (inputs 0) :=
  validate (by unfold accepts; decide +kernel)
def route := evaluate (run 0) (pathProof 0) (bottom 0)
theorem ready : Every .empty route (natural 0) :=
  (checked.app pathChecked).app bottomChecked

def data (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.Lattice.op i) fun j =>
  k (Relative.Lattice.comm i j) fun c => k (Horn.lowerBound i b j) fun l =>
  k (Horn.upperBound i e j) fun r => k (GlueLift.mapType i) fun m =>
  k (arrow i) fun a => k (arr (app a b) (app a e)) fun f =>
  k (shiftType i e a) fun g => k (all (arr i i) (offer i b m a)) fun h =>
  k (compatible b a f g) fun u =>
  k (target i e m a) fun s => k (all (arr i i) (marked i e m a g))
    (body i b e j c l r m a f g h u s)
def compare (i b a f g k : Form) :=
  all i fun y => all (app a b) fun z => eq (app f z) (two g y (two k y z))
def rule := data all fun i b e j c l r _ a f g h _ _ _ =>
  compare i b a f g (rise i b e j c l r a (pathAt i b e a h))
def direct := lam natural fun k =>
  data lam fun i b e j c l r m a f g h u s v =>
    let fwd := pathAt i b e a h
    let cont := three (six k i b e m a g) h s v
    lam i fun y => lam (app a b) fun z =>
      let q := five cont (segment i j y) y (meetStart i b j c l y) (app r y) z
      chain 0 (app a e) (app f z) (two g b z)
        (two g y (two (rise i b e j c l r a fwd) y z)) (app u z) q

theorem directChecked : Every .empty (direct 0) (arr natural rule 0) :=
  validate (by unfold accepts; decide +kernel)
def result := Expr.two .app (direct 0) route
theorem resultReady : Every .empty result (rule 0) :=
  directChecked.app ready

end Passage
end RSTT.FlatParameters.Derivation.Glue36
