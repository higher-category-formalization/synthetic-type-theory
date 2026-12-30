import FlatParameters.PromotionClip

/-! Correct both endpoints by transport. The starting and ending proofs need no strict computation rule. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

def loopBase (a b u x : Form) :=
  all a fun v => all (eq b v) fun p => all (eq v b) fun q =>
    eq (carry 0 a u v (carry 0 a u b x v p) b q) x

def loop := lam (U 0) fun a => lam a fun b => lam (Relative.isSet a) fun s =>
  lam (arr a (U 0)) fun u => lam (app u b) fun x =>
    let d := lam a fun v => lam (eq b v) fun p =>
      all (eq v b) fun q => eq (carry 0 a u v (carry 0 a u b x v p) b q) x
    let w := lam (eq b b) fun q =>
      let h := lam (eq b b) fun r => eq (carry 0 a u b x b r) x
      carry 0 (eq b b) h (refl b) (refl x) q (four s b b (refl b) q)
    lam a fun v => lam (eq b v) (induction 0 a b d w v)

def loopType := all (U 0) fun a => all a fun b => all (Relative.isSet a) fun _ =>
  all (arr a (U 0)) fun u => all (app u b) (loopBase a b u)

theorem loopChecked : Every .empty (loop 0) (loopType 0) :=
  validate (by unfold accepts; decide +kernel)

def lifts (a b u : Form) :=
  all (arr a a) fun l => arr (app u (app l b)) (all a fun r => app u (app l r))
def initialValue (a b u v : Form) :=
  all (arr a a) fun l => all (app u (app l b)) fun y => eq (three v l y b) y
def constantValue (a b u v : Form) :=
  all (app u b) fun x => all a fun r => eq (three v (constLine a b) x r) x

def moveAt (a b u v x l r z p q : Form) :=
  let w := carry 0 a u b x (app l b) p
  carry 0 a u (app l r) (three v l w r) z q
def marked (a b u v x : Form) :=
  lam (arr a a) fun l => lam a fun r => lam a fun z =>
    markings lam b l r z (moveAt a b u v x l r z)

def parameters (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind (Relative.isSet a) fun s =>
  bind (arr a (U 0)) fun u => bind (lifts a b u) fun v =>
  bind (initialValue a b u v) fun h => bind (constantValue a b u v) fun c =>
  bind (app u b) (k a b s u v h c)

def origin := lam loopType fun cancel =>
  parameters lam fun a b s u v h _ x =>
  lam (arr a a) fun l => markings lam b l b b fun p q =>
    let y := app l b
    let w := carry 0 a u b x y p
    let t := lam (app u y) fun i => carry 0 a u y i b q
    let c := ap t (two h l w)
    chain 0 (app u b) (app t (three v l w b)) (app t w) x c (two (six cancel a b s u x y) p q)

def originType := parameters all fun a b _ u v _ _ x =>
  begins a b (marked a b u v x) x
def stationary := parameters lam fun _ _ _ _ _ _ c x => app c x
def stationaryType := parameters all fun a b _ u v _ _ x =>
  fixed a b (marked a b u v x) x

theorem originChecked : Every .empty (origin 0) (arr loopType originType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem stationaryChecked : Every .empty (stationary 0) (stationaryType 0) :=
  validate (by unfold accepts; decide +kernel)

def originOp := app origin loop
theorem originReady : Every .empty (originOp 0) (originType 0) :=
  originChecked.app loopChecked

end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
