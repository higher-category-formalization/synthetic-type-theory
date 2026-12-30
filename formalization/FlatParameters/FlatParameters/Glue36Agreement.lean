import FlatParameters.Glue36Anchor

/-! Normalize a path of lifts so that the resulting fiber agrees with its specified value over every proof of the lower endpoint. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Agreement
open Anchor (adjusted)
def restricted (i b t : Form) := all i fun j => arr (eq j b) (app t j)
def goal (i b u v : Form) := all i fun j => all (eq j b) fun p => eq (two u j p) (app v j)
def readRule := all (U 0) fun i => all i fun b => arr (Relative.isSet i)
  (all (arrow i) fun t => all (restricted i b t) fun u => all (rows i t) fun v =>
    arr (eq (two u b (refl b)) (app v b)) (goal i b u v))
def read := lam (U 0) fun i => lam i fun b => lam (Relative.isSet i) fun s =>
  lam (arrow i) fun t => lam (restricted i b t) fun u => lam (rows i t) fun v =>
  lam (eq (two u b (refl b)) (app v b)) fun q =>
  lam i fun j => lam (eq j b) fun p =>
    let r := lam i fun x => lam (eq b x) fun _ => all (eq x b) fun e => eq (two u x e) (app v x)
    let start := lam (eq b b) fun h =>
      carry 0 (eq b b) (lam (eq b b) fun l => eq (two u b l) (app v b))
        (refl b) q h (four s b b (refl b) h)
    app (induction 0 i b r start j (back 0 i j b p)) p
theorem readReady : Every .empty (read 0) (readRule 0) :=
  validate (by unfold accepts; decide +kernel)

def labels (i a f y : Form) := lam i fun j => Form.fiber a f (app y j)
def data (k : Disjunction.Binder)
    (t : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (Relative.isSet i) fun s =>
  k (U 0) fun a => k (U 0) fun d => k (arr a d) fun f => k (arr i d) fun y =>
  k a fun x => k (eq (app f x) (app y b)) fun p => k a fun z => k (eq x z) fun e =>
  k (all i fun j => eq (app f z) (app y j)) fun h =>
  k (restricted i b (labels i a f y)) (t i b s a d f y x p z e h)
def first (b a f y x p u : Form) :=
  eq (two u b (refl b)) (pair (Form.fiber a f (app y b)) x p)
def correction (b a d f y x p z e h j : Form) :=
  adjusted a d f (app y b) x p z e (app h b) (app y j) (app h j)
def lift (i b a d f y x p z e h : Form) := lam i fun j =>
  pair (Form.fiber a f (app y j)) z (correction b a d f y x p z e h j)
def rule := data all fun i b _ a d f y x p z e h u =>
  arr (first b a f y x p u) (goal i b u (lift i b a d f y x p z e h))
def proof := lam readRule fun r => lam Anchor.rule fun c =>
  data lam fun i b s a d f y x p z e h u => lam (first b a f y x p u) fun v =>
    let w := lift i b a d f y x p z e h
    let l := three (six c a d f (app y b) x p) z e (app h b)
    let t := Form.fiber a f (app y b)
    let init := chain 0 t (two u b (refl b)) (pair t x p) (app w b) v l
    app (six r i b s (labels i a f y) u w) init
def args := arr readRule (arr Anchor.rule rule)
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (proof 0) (read 0) Anchor.op
theorem ready : Every .empty op (rule 0) := (proofChecked.app readReady).app Anchor.ready
end Agreement

end RSTT.FlatParameters.Derivation.Glue36
