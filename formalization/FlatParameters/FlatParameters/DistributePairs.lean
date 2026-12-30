import FlatParameters.DistributePaths

/-! Distribution of a dependent product over a family of dependent sums.
The right triangle does not rely on definitional function eta. -/
namespace RSTT.FlatParameters.Derivation.Distribute
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows)
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def point (a d j : Form) := Form.sum (app a j) (app (app d j))
def together (i a d : Form) := all i (point a d)
def lower (i t : Form) := lam i fun j => fst (app t j)
def higher (i t : Form) := lam i fun j => snd (app t j)
def divide (i a d : Form) := lam (together i a d) fun t =>
  pair (divided i a d) (lower i t) (higher i t)
def join (i a d : Form) := lam (divided i a d) fun z => lam i fun j =>
  pair (point a d j) (app (fst z) j) (app (snd z) j)

def toIdentity := params all fun i a d =>
  GluingHorn.triangles (together i a d) (join i a d) (divide i a d)
def toBody := lam Probes.Comparison.etaType fun rep => lam GluingHorn.fe fun ext =>
  params lam fun i a d => lam (together i a d) fun t =>
    let z := lam i fun j => pair (point a d j) (fst (app t j)) (snd (app t j))
    five ext i (lam i (point a d)) z t
      (lam i fun j => three rep (app a j) (app d j) (app t j))

def fromIdentity := params all fun i a d =>
  GluingHorn.triangles (divided i a d) (divide i a d) (join i a d)
def fromBody := lam Probes.Comparison.etaType fun rep => lam compare fun move =>
  params lam fun i a d => lam (divided i a d) fun z =>
    let c := divided i a d
    let f := fst z
    let g := snd z
    let f₁ := lam i (app f)
    let g₁ := lam i (app g)
    let h := lam i fun j => refl (app f j)
    let k := lam i fun j => refl (app g j)
    let p := three (six move i a d f₁ f h) g₁ g k
    let q := three rep (rows i a) (lam (rows i a) (upper i d)) z
    chain 0 c (pair c f₁ g₁) (pair c f g) z p q

def toArgs := arr Probes.Comparison.etaType (arr GluingHorn.fe toIdentity)
def fromArgs := arr Probes.Comparison.etaType (arr compare fromIdentity)
theorem toChecked : Every .empty (toBody 0) (toArgs 0) :=
  validate (by unfold accepts; decide +kernel)
theorem fromChecked : Every .empty (fromBody 0) (fromArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def left := evaluate (toBody 0) Probes.Comparison.etaTerm.read extProof.read
def right := evaluate (fromBody 0) Probes.Comparison.etaTerm.read comparison
theorem leftReady : Every .empty left (toIdentity 0) :=
  (toChecked.app Probes.Comparison.etaTyped).app GluingHorn.feTyped
theorem rightReady : Every .empty right (fromIdentity 0) :=
  (fromChecked.app Probes.Comparison.etaTyped).app ready

end RSTT.FlatParameters.Derivation.Distribute
