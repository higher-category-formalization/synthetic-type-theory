import FlatParameters.Glue36Along

/-! Normalize the two endpoints of the line t ↦ j ∨ t. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open Relative.Lattice (comm bottomJoin topJoin)
def options (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.Lattice.op i) fun j =>
  k (comm i j) fun c => k (bottomJoin i b j) fun l => k (topJoin i e j) fun r =>
  k (Relative.isSet i) fun s => k (arr i (U 0)) fun a => k (moves i b e a) (f i b e j c l r s a)
def startAt (i b j c l x : Form) :=
  chain 0 i x (two j b x) (two j x b) (back 0 i (two j b x) x (app l x)) (two c b x)
def endAt (i e j c r x : Form) :=
  chain 0 i (two j x e) (two j e x) e (two c x e) (app r x)
def segment (i j x : Form) := lam i (two j x)
def along (i b e j c l r a w : Form) := lam i fun x => lam (app a x) fun z =>
  move i b e a w x e (segment i j x) (startAt i b j c l x) (endAt i e j c r x) z
def shiftType (i e a : Form) := all i fun x => arr (app a x) (app a e)
def path := options lam fun i b e j c l r _ a w => along i b e j c l r a w
def pathRule := options all fun i _ e _ _ _ _ _ a _ => shiftType i e a
theorem pathChecked : Every .empty (path 0) (pathRule 0) :=
  validate (by unfold accepts; decide +kernel)

def idLine (i : Form) := lam i id
def highLine (i e : Form) := lam i fun _ => e
def lowerRule := options all fun i b e j c l r _ a w =>
  all (app a b) fun z => eq (two w (idLine i) z) (two (along i b e j c l r a w) b z)
def upperRule := options all fun i b e j c l r _ a w =>
  all (app a e) fun z => eq (two w (highLine i e) z) (two (along i b e j c l r a w) e z)

def lowerBody := lam compares fun h => options lam fun i b e j c l r s a w =>
  lam (app a b) fun z =>
    let u := six h i b e s a w
    let v := six u b e (idLine i) (refl b) (refl e) z
    four v (segment i j b) l (startAt i b j c l b) (endAt i e j c r b)
def upperBody := lam compares fun h => options lam fun i b e j c l r s a w =>
  lam (app a e) fun z =>
    let u := six h i b e s a w
    let v := six u e e (highLine i e) (refl e) (refl e) z
    four v (segment i j e) r (startAt i b j c l e) (endAt i e j c r e)

theorem lowerChecked : Every .empty (lowerBody 0) (arr compares lowerRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem upperChecked : Every .empty (upperBody 0) (arr compares upperRule 0) :=
  validate (by unfold accepts; decide +kernel)

def lowerOp := Expr.two .app (lowerBody 0) compareOp
def upperOp := Expr.two .app (upperBody 0) compareOp
theorem lowerReady : Every .empty lowerOp (lowerRule 0) := lowerChecked.app compareReady
theorem upperReady : Every .empty upperOp (upperRule 0) := upperChecked.app compareReady

end RSTT.FlatParameters.Derivation.Glue36
