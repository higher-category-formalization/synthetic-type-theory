import FlatParameters.Glue36Climb
import FlatParameters.Glue36Stationary

/-! Applying transport to a fixed target commutes with identification
of the input fiber. Both paths of the transported edge are retained. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Passage
def moveEnd (i a g x z y p : Form) :=
  eq (two g x z) (two g y (carry 0 i a x z y p))
def pathData (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun e => k (arrow i) fun a => k (shiftType i e a) fun g =>
  k i fun x => k (app a x) (body i e a g x)
def pathRule := pathData all fun i _ a g x z =>
  all i fun y => all (eq x y) (moveEnd i a g x z y)
def pathProof := pathData lam fun i _ a g x z =>
  lam i fun u => lam (eq x u) fun q =>
    induction 0 i x (lam i fun y => lam (eq x y) (moveEnd i a g x z y)) (refl (two g x z)) u q

def offer (i b m a l : Form) := GlueLift.select i b (mapTo i a l) (app m (mapTo i a l))
def target (i e m a : Form) :=
  let y := app a e
  all (arr i y) fun f => arr (two m (const i y) f)
    (all i fun s => all i fun t => eq (app f s) (app f t))
def push (i g l t : Form) := lam i fun j => two g (app l j) (app t j)
def marked (i e m a g l : Form) := all (rows i (mapTo i a l)) fun t =>
  arr (two m (mapTo i a l) t) (two m (const i (app a e)) (push i g l t))
def enter (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (GlueLift.mapType i) fun m =>
  k (arrow i) fun a => k (shiftType i e a) fun g => k (target i e m a) fun s =>
  k (arr i i) fun l => k (offer i b m a l) fun h => k (marked i e m a g l)
    (body i b e m a g s l h)
def pushed := enter all fun _ b e _ a g _ l h _ =>
  all (app a (app l b)) fun z =>
    eq (two g (app l b) z) (two g (app l e) (app (fst (app h z)) e))
def bottom := enter lam fun i b e _ a g s l h v =>
  lam (app a (app l b)) fun z =>
    let f := fst (app h z)
    let u := fst (snd (app h z))
    let r := snd (snd (app h z))
    let y := app a e
    let q := ap (app g (app l b)) u
    let t := four s (push i g l f) (two v f r) b e
    chain 0 y (two g (app l b) z) (two g (app l b) (app f b)) (two g (app l e) (app f e))
      (back 0 y (two g (app l b) (app f b)) (two g (app l b) z) q) t

theorem pathChecked : Every .empty (pathProof 0) (pathRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem bottomChecked : Every .empty (bottom 0) (pushed 0) :=
  validate (by unfold accepts; decide +kernel)

end Passage
end RSTT.FlatParameters.Derivation.Glue36
