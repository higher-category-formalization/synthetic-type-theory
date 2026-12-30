import FlatParameters.RelativeBounded

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Evaluation at the chosen order proof recovers the original
prescription on each edge. -/

def evaluateAt :=
  lam (U 0) fun a => lam (arr a (U 0)) fun d => lam a fun i => lam (app d i) fun x =>
  lam (anchored a d i x) fun l => lam (Induction.sections a d) fun k =>
  lam (eq k (fst l)) fun p =>
    let b := Induction.sections a d
    let m := lam b fun u => eq (app u i) x
    carry 0 b m (fst l) (snd l) k (back 0 b k (fst l) p)

def evaluateType :=
  all (U 0) fun a => all (arr a (U 0)) fun d => all a fun i => all (app d i) fun x =>
  all (anchored a d i x) fun l => all (Induction.sections a d) fun k =>
  arr (eq k (fst l)) (eq (app k i) x)

theorem evaluateChecked : Every .empty (evaluateAt 0) (evaluateType 0) :=
  validate (by unfold accepts; decide +kernel)

def source (a b e m d : Form) := lines a b e (lineType a m d)
def onL (a b e v l c : Form) :=
  all a fun i => all (cut b e i b) fun z => eq (four c i b z (app v i)) (app l i)
def onR (a b e w k c : Form) :=
  all a fun j => all (cut b e e j) fun z => eq (four c e j z (app w j)) (app k j)
def resultAt (a b e m v w d l k : Form) :=
  sum (source a b e m d) fun c => Form.prod (onL a b e v l c) (onR a b e w k c)

def compute :=
  lam evaluateType fun f =>
  preparedArgs lam fun a b e m _ v w _ d l k _ x y =>
  lam (field a b e m d x y) fun g =>
    let c := fst g
    let u := lam a fun i => lam (cut b e i b) fun z =>
      let t := six f (ord m b i) (two d i b) (app v i) (app l i) (app x i) (three c i b z)
      app t (two (fst (snd g)) i z)
    let t := lam a fun j => lam (cut b e e j) fun z =>
      let t := six f (ord m j e) (two d e j) (app w j) (app k j) (app y j) (three c e j z)
      app t (two (snd (snd g)) j z)
    pair (resultAt a b e m v w d l k) c
      (pair (Form.prod (onL a b e v l c) (onR a b e w k c)) u t)

def computeType := preparedArgs all fun a b e m _ v w _ d l k _ x y =>
  arr (field a b e m d x y) (resultAt a b e m v w d l k)

theorem computeChecked : Every .empty (compute 0) (arr evaluateType computeType 0) :=
  validate (by unfold accepts; decide +kernel)

def computeOp := app compute evaluateAt
theorem computeReady : Every .empty (computeOp 0) (computeType 0) :=
  computeChecked.app evaluateChecked

end RSTT.FlatParameters.Derivation.Relative
