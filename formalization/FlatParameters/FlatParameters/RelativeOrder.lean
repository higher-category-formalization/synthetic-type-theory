import FlatParameters.RelativeInd

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! A section over a proposition specified at one point. Normalize
the path at the chosen proof before transporting in the family. -/

def anchored (a d i x : Form) :=
  sum (Induction.sections a d) fun f => eq (app f i) x

def extendAt :=
  lam (U 0) fun a => lam (mere a) fun h => lam (arr a (U 0)) fun d =>
  lam a fun i => lam (app d i) fun x =>
    let p := two h i i
    let v := lam a fun j =>
      chain 0 a i i j (back 0 a i i p) (two h i j)
    let f := lam a fun j => carry 0 a d i x j (app v j)
    let r := eq i i
    let u := chain 0 a i i i (back 0 a i i p) p
    let m := lam r fun t => eq (carry 0 a d i x i t) x
    let l := back 0 r u (refl i) (Disjunction.undo 0 a i i p)
    pair (anchored a d i x) f (carry 0 r m (refl i) (refl x) u l)

def extendAtType :=
  all (U 0) fun a => arr (mere a) (all (arr a (U 0)) fun d =>
  all a fun i => all (app d i) (anchored a d i))

theorem extendAtChecked : Every .empty (extendAt 0) (extendAtType 0) :=
  validate (by unfold accepts; decide +kernel)

def identify :=
  lam strong fun s =>
  lam (U 0) fun a => lam (mere a) fun h => lam (arr a (U 0)) fun d =>
  lam a fun i => lam (Induction.sections a d) fun f => lam (Induction.sections a d) fun g =>
  lam (eq (app f i) (app g i)) fun e =>
    let m := lam a fun j => eq (app f j) (app g j)
    let k := lam a fun j => carry 0 a m i e j (two h i j)
    fst (fst (five s a d f g k))

def identifyType :=
  all (U 0) fun a => arr (mere a) (all (arr a (U 0)) fun d =>
  all a fun i => all (Induction.sections a d) fun f => all (Induction.sections a d) fun g =>
  arr (eq (app f i) (app g i)) (eq f g))

theorem identifyChecked : Every .empty (identify 0) (arr strong identifyType 0) :=
  validate (by unfold accepts; decide +kernel)

def identifyOp := Expr.two .app (identify 0) strongProof.read
theorem identifyReady : Every .empty identifyOp (identifyType 0) :=
  identifyChecked.app strongChecked

end RSTT.FlatParameters.Derivation.Relative
