import FlatParameters.ArrowGluing

namespace RSTT.FlatParameters.Derivation.ArrowIdentity
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (specialize)
open RelativeGluing (glued)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000


open RelativeGluing (rows)
open GlueLift (select)
def selected (i b a c h m : Form) :=
  let v := VerticalTransport.line i b a c h
  GlueLift.select i b v m
def packed (b e a c h s : Form) :=
  let u := start b a c h
  let t := finish b e a c h
  record u t (lam u fun v => app (fst (app s v)) e)
def point (i b e : Form) := inputs all fun a c h =>
  all (arr (rows i (VerticalTransport.line i b a c h)) (U 0)) fun m =>
    all (selected i b a c h m) fun s => arr (VerticalTransport.compare b e a c h s)
      (eq (packed b e a c h s) (record a c h))
def pointRule := all (U 0) fun i => all i fun b => all i fun e => arr (decoded b e) (point i b e)
def pointBody := lam (U 0) fun i => lam i fun b => lam i fun e => lam (decoded b e) fun p =>
  inputs lam fun a c h =>
  lam (arr (rows i (VerticalTransport.line i b a c h)) (U 0)) fun m =>
  lam (selected i b a c h m) fun s => lam (VerticalTransport.compare b e a c h s) fun r =>
    five p a c h (lam (start b a c h) fun v => app (fst (app s v)) e) (fst r)
theorem pointBodyChecked : Every .empty (pointBody 0) (pointRule 0) :=
  validate (by unfold accepts; decide +kernel)



def pointOp := evaluate (evaluate (pointBody 0) (I 0) (lo 0)) (hi 0) compareOp
theorem pointTyped (Γ : Env) : Judges Γ pointOp (point I lo hi 0) :=
  ((((RelativeGluing.specialize pointBodyChecked Γ).app (.basic .interval)).app (.basic .lo)).app
    (.basic .hi)).app (compareTyped Γ)

end RSTT.FlatParameters.Derivation.ArrowIdentity
