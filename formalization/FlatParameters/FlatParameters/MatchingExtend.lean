import FlatParameters.MatchingOrigin

/-! Transport prescribed values from the boundary. Normalize
the chosen path at height zero before transporting. No computation
rule for the chosen order witness is needed. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def fromSide (d : Frame) (p k y : Form) :=
  lam d.source fun z => lam (zero d z) fun r =>
    let w := base d (fst z)
    let h := two k w (refl d.b)
    let path := chain 0 d.source w w z (back 0 d.source w w h) (two k z r)
    carry 0 d.source p w (app y (fst z)) z path

def normalize := lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam a fun x => lam (app p x) fun u => lam (eq x x) fun h =>
    let t := eq x x
    let m := lam t fun v => eq (carry 0 a p x u x v) u
    let q := chain 0 a x x x (back 0 a x x h) h
    carry 0 t m (refl x) (refl u) q (back 0 t q (refl x) (Disjunction.undo 0 a x x h))
def normType := all (U 0) fun a => all (arr a (U 0)) fun p =>
  all a fun x => all (app p x) fun u => all (eq x x) fun h =>
    eq (carry 0 a p x u x (chain 0 a x x x (back 0 a x x h) h)) u
theorem normChecked : Every .empty (normalize 0) (normType 0) :=
  validate (by unfold accepts; decide +kernel)

def onto := lam GluingHorn.fe fun ext => lam normType fun norm =>
  setup lam fun d => lam (origin d) fun k => lam (arr d.source (U 0)) fun p =>
  lam (markedSide d p) fun y =>
    let u := fromSide d p k y
    let l := lam d.i fun i => five norm d.source p (base d i) (app y i) (two k (base d i) (refl d.b))
    let v := lam d.i fun i => app p (base d i)
    let m := five ext d.i v (app (run d p) u) y l
    pair (Form.fiber (markedAt d p) (run d p) y) u m
def ontoType := setup all fun d => arr (origin d)
  (all (arr d.source (U 0)) fun p => covers (markedAt d p) (markedSide d p) (run d p))
def ontoArgs := arr GluingHorn.fe (arr normType ontoType)
theorem ontoChecked : Every .empty (onto 0) (ontoArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def ontoOp := evaluate (onto 0) extProof.read (normalize 0)
theorem ontoReady : Every .empty ontoOp (ontoType 0) :=
  (ontoChecked.app GluingHorn.feTyped).app normChecked

end RSTT.FlatParameters.Derivation.Matching
