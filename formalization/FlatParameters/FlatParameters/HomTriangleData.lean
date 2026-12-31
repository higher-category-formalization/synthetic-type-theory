import FlatParameters.HomDiagonal
import FlatParameters.HomEdgePath
import FlatParameters.HomEdgeEta

/-! A line of arrows gives two triangles with the same diagonal.
Use either the first row or the last column as the comparison map. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Square
open Horn (frame reflexive condition)
open Difference (diff same)

def args (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form) :=
  frame bind fun i b e m s => bind (reflexive i m) fun v =>
  bind (U n) fun t => bind (Grid.smallPaths t) fun codes =>
  bind (condition i b e m t) fun seg => bind t fun a => bind t fun d =>
  bind (arr i (Edge.space i b e t a d)) (body i b e m s v t codes seg a d)

def row (z j : Form) := fst (app z j)
def val (z j k : Form) := app (row z j) k
def left (z j : Form) := fst (snd (app z j))
def right (z j : Form) := snd (snd (app z j))
def diagram (upper : Bool) (i z : Form) :=
  lam i fun u => lam i fun v => if upper then val z u v else val z v u
def projection (upper : Bool) (i b e z : Form) :=
  lam i fun u => lam i fun v => if upper then val z e v else val z b u
def bottom (n : Nat) (upper : Bool) (i b e t a z : Form) :=
  lam i fun u => if upper then diff n t (val z u b) (val z e b) a (left z u) (left z e)
    else refl (val z b u)
def top (n : Nat) (upper : Bool) (i b e t d z : Form) :=
  lam i fun v => if upper then refl (val z e v)
    else diff n t (val z v e) (val z b e) d (right z v) (right z b)

def corner (n : Nat) (upper : Bool) (i b e t a d z : Form) :=
  eq (app (top n upper i b e t d z) b) (app (bottom n upper i b e t a z) e)
def given (n : Nat) (upper : Bool) := args n all fun i b e _ _ _ t _ _ a d z =>
  corner n upper i b e t a d z
def close (n : Nat) (upper : Bool) := lam (same n) fun h =>
  args n lam fun _ b e _ _ _ t _ _ a d z =>
    if upper then
      let x := val z e b
      let p := left z e
      back n (eq x x) (diff n t x x a p p) (refl x) (four h t x a p)
    else four h t (val z b e) d (right z b)
def closeArgs (n : Nat) (upper : Bool) := arr (same n) (given n upper)
def solution (n : Nat) (upper : Bool) (i b e t a d z : Form) :=
  Diagonal.solution i b e (diagram upper i z) (projection upper i b e z)
    (bottom n upper i b e t a z) (top n upper i b e t d z)
def result (n : Nat) (upper : Bool) := args n all fun i b e _ _ _ t _ _ a d z =>
  solution n upper i b e t a d z
def compare (n : Nat) (upper : Bool) := lam (Diagonal.goal n) fun u => lam (given n upper) fun c =>
  args n lam fun i b e m s v t codes seg a d z =>
    let under := fun k => three (six k i b e m s v) t codes seg
    let h := three (under c) a d z
    five (under u) (diagram upper i z) (projection upper i b e z)
      (bottom n upper i b e t a z) (top n upper i b e t d z) h
def compareArgs (n : Nat) (upper : Bool) := arr (Diagonal.goal n) (arr (given n upper) (result n upper))

theorem closeChecked0Lower : Every .empty
    (close 0 false 0) (closeArgs 0 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem closeChecked0Upper : Every .empty
    (close 0 true 0) (closeArgs 0 true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem closeChecked1Lower : Every .empty
    (close 1 false 0) (closeArgs 1 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem closeChecked1Upper : Every .empty
    (close 1 true 0) (closeArgs 1 true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem compareChecked0Lower : Every .empty
    (compare 0 false 0) (compareArgs 0 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem compareChecked0Upper : Every .empty
    (compare 0 true 0) (compareArgs 0 true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem compareChecked1Lower : Every .empty
    (compare 1 false 0) (compareArgs 1 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem compareChecked1Upper : Every .empty
    (compare 1 true 0) (compareArgs 1 true 0) :=
  validate (by unfold accepts; decide +kernel)

end Square
end RSTT.FlatParameters.Derivation.HomLocality
