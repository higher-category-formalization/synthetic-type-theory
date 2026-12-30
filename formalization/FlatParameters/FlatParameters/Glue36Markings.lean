import FlatParameters.VerticalTransport
import FlatParameters.RelativeInterval

/-! Transport along a varying line with prescribed source and target. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Markings
def curves (a : Form) := arr a a
def ends (k : Disjunction.Binder) (b e x y l : Form) (f : Form → Form → Form) :=
  k (eq x (app l b)) fun p => k (eq (app l e) y) (f p)
def motive (a b e x y : Form) := all (curves a) fun l => ends all b e x y l fun _ _ => U 0
def each (b e x y d l : Form) := ends all b e x y l (two (app d l))
def args (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k a fun b => k a fun e => k (Relative.isSet a) fun s =>
  k a fun x => k a fun y => k (curves a) fun l =>
  ends k b e x y l fun p q =>
  k (motive a b e x y) fun d =>
  k (three d l p q) fun u => k (curves a) (f a b e s x y l p q d u)
def starts := args all fun _ b e _ x y l _ _ d _ _ => each b e x y d l
def start := args lam fun _ b e s x y l p q d u _ =>
  ends lam b e x y l fun h k =>
    let z := eq x (app l b)
    let w := carry 0 z (lam z fun v => three d l v q) p u h (four s x (app l b) p h)
    carry 0 (eq (app l e) y) (two d l h) q w k (four s (app l e) y q k)
theorem startChecked : Every .empty (start 0) (starts 0) :=
  validate (by unfold accepts; decide +kernel)

def rule := args all fun a b e _ x y l _ _ d _ t =>
  arr (all a fun j => eq (app t j) (app l j)) (each b e x y d t)
def body := lam starts fun base => lam GluingHorn.fe fun ext =>
  args lam fun a b e s x y l p q d u t =>
    lam (all a fun j => eq (app t j) (app l j)) fun h =>
      let r := five ext a (const a a) t l h
      let v := back 0 (curves a) t l r
      let j := six (six base a b e s x y) l p q d u t
      carry 0 (curves a) (lam (curves a) (each b e x y d)) l j t v
theorem checked : Every .empty (body 0) (arr starts (arr GluingHorn.fe rule) 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (body 0) (start 0) extProof.read
theorem ready : Every .empty op (rule 0) :=
  (checked.app startChecked).app GluingHorn.feTyped

end Markings

end RSTT.FlatParameters.Derivation.Glue36
