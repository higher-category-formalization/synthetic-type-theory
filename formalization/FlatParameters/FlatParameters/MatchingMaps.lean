import FlatParameters.MatchingSquare
import FlatParameters.MatchingTest

/-! Evaluation of the equality at the lower edge and the
path tracking the change of order proof at the initial vertex. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def destination (d : Frame) (t h : Form) := lam d.i fun i => three t i i (app h i)
def chosen (d : Frame) (h : Form) :=
  four d.r d.b d.b (app d.v d.b) (app h d.b)
def common (d : Frame) (h t : Form) := ap (two t d.b d.b) (chosen d h)
def move (d : Frame) (h a f t p : Form) :=
  let c := app a d.b
  let x := app (d.first t) d.b
  let y := app (destination d t h) d.b
  chain 0 c y x (app f d.b) (back 0 c x y (common d h t)) p
def endpoint (d : Frame) (a : Form) := lam (d.sectionOf a) fun s => app s d.b
def literal (d : Frame) (h a f : Form) := lam (standard d a f) fun z =>
  pair (pointed d a f) (destination d (fst z) h)
    (move d h a f (fst z) (ap (endpoint d a) (snd z)))
def readAt (d : Frame) (h a f : Form) := lam (tagged d a f) fun z =>
  pair (pointed d a f) (destination d (fst z) h)
    (move d h a f (fst z) (app (snd z) d.b))
def mark (d : Frame) (a f : Form) := lam (standard d a f) fun z =>
  pair (tagged d a f) (fst z)
    (app (Relative.pointwise d.i a (d.first (fst z)) f) (snd z))

def markTerm := lam totalOn fun tot => lam Relative.strong fun ext =>
  familyParams lam fun d a f =>
    let b := d.triangles a
    let p := lam b fun t => eq (d.first t) f
    let q := lam b fun t => Relative.links d.i (d.first t) f
    let u := lam b fun t => Relative.pointwise d.i a (d.first t) f
    five tot b p q u (lam b fun t => four ext d.i a (d.first t) f)

def markType := familyParams all fun d a f =>
  isEquiv (standard d a f) (tagged d a f) (mark d a f)
def markArgs := arr totalOn (arr Relative.strong markType)
theorem markChecked : Every .empty (markTerm 0) (markArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def markOp := evaluate (markTerm 0) (totalProof 0) strongProof.read
theorem markTyped (Γ : Env) : Judges Γ markOp (markType 0) := by
  have k : Judges Γ (markTerm 0) (markArgs 0) := markChecked.closed 0 Γ
  have e : Judges Γ strongProof.read (Relative.strong 0) := Relative.strongChecked.closed 0 Γ
  exact (k.app (totalReady Γ)).app e

def fixed (d : Frame) (h a f : Form) := isEquiv (standard d a f) (pointed d a f) (literal d h a f)
def middle (d : Frame) (h a f : Form) := isEquiv (tagged d a f) (pointed d a f) (readAt d h a f)

end RSTT.FlatParameters.Derivation.Matching
