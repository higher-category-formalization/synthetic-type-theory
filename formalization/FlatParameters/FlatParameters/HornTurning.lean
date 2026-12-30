import FlatParameters.HornDiagonal

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! At the corner the supplied overlap is y(0) → x(1).
Turn it back to the orientation of the input path. -/

def reverseAt (a x y p : Form) :=
  chain 0 a y y x (refl y) (back 0 a x y (chain 0 a x x y (refl x) p))

def turnAt (a x y p z : Form) :=
  all (eq z y) fun d => all (eq z x) fun c =>
    arr (eq (chain 0 a z y x d (reverseAt a x y p)) c) (eq (chain 0 a z x y c p) d)

def turn :=
  lam (U 0) fun a => lam a fun x => lam a fun y => lam (eq x y) fun p => lam a fun z =>
    let m := lam a fun i => lam (eq x i) fun q => turnAt a x i q z
    let d := lam (eq z x) fun u => lam (eq z x) fun v => lam (eq u v) (back 0 (eq z x) u v)
    induction 0 a x m d y p

def turnType :=
  all (U 0) fun a => all a fun x => all a fun y => all (eq x y) fun p => all a fun z =>
    turnAt a x y p z

theorem turnChecked : Every .empty (turn 0) (turnType 0) :=
  validate (by unfold accepts; decide +kernel)

def prepend (a x y p : Form) :=
  induction 0 a x (lam a fun u => lam (eq x u) fun v =>
    eq v (chain 0 a x x u (refl x) v)) (refl (refl x)) y p

def changeBase (a f y b i j q : Form) :=
  eq (app b i) (chain 0 a (app f i) (app f j) y (ap f q) (app b j))

def compareBases :=
  lam (U 0) fun r => lam (U 0) fun a => lam (arr r a) fun f =>
  lam a fun y => lam (all r fun u => eq (app f u) y) fun b =>
  lam r fun i => lam r fun j => lam (eq i j) fun q =>
    induction 0 r i (lam r fun v => lam (eq i v) (changeBase a f y b i v))
      (prepend a (app f i) y (app b i)) j q

def compareBasesType :=
  all (U 0) fun r => all (U 0) fun a => all (arr r a) fun f =>
  all a fun y => all (all r fun u => eq (app f u) y) fun b =>
  all r fun i => all r fun j => all (eq i j) (changeBase a f y b i j)

theorem compareBasesChecked : Every .empty (compareBases 0) (compareBasesType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Seam
