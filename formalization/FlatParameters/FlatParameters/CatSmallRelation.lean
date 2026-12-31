import FlatParameters.HomSmallCodes

/-! A reflexive small relation that implies equality suffices to code
paths. Normalize its comparison at the diagonal before path induction.
No uniqueness or computation law for the comparison is needed. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000

namespace SmallRelation

def compare (t x d : Form) := all t fun y => arr (app d y) (eq x y)
def rule := all (U 1) fun t => all t fun x => all (arr t (U 0)) fun d =>
  arr (app d x) (arr (compare t x d) (all t fun y => Grid.code (eq x y)))

def encode (t x d e y : Form) := lam (eq x y) fun p => carry 0 t d x e y p
def decode (t x d e r y : Form) := lam (app d y) fun z =>
  chain 1 t x x y (back 1 t x x (two r x e)) (two r y z)

def returns (t x d e r y : Form) := lam (eq x y) fun p =>
  let m := lam t fun v => lam (eq x v) fun q =>
    eq (app (decode t x d e r v) (app (encode t x d e v) q)) q
  induction 1 t x m (Disjunction.undo 1 t x x (two r x e)) y p

def proof := lam (U 1) fun t => lam t fun x => lam (arr t (U 0)) fun d =>
  lam (app d x) fun e => lam (compare t x d) fun r => lam t fun y =>
    let f := encode t x d e y
    let g := decode t x d e r y
    let h := returns t x d e r y
    let a := eq x y
    let b := app d y
    pair (Grid.code a) b (pair (Grid.split a b) f (pair (Grid.backMap a b f) g h))

theorem checked : Every .empty (proof 0) (rule 0) :=
  validate (by unfold accepts; decide +kernel)

end SmallRelation
end RSTT.FlatParameters.Derivation.HomLocality
