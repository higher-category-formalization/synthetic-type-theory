import FlatParameters.CutDirect

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Composition in a pointwise Segal family over the actual interval.
Each output triangle has two prescribed short edges and a clipped
long edge at the same parameter. -/

def K (i : Form) := segment Form.I Relative.Lattice.meet i
def low (i : Form) := bottom Form.I Form.lo Relative.Lattice.meet (constant .botLe) i
def diag (i : Form) := endpt Form.I Relative.Lattice.meet (constant .leSelf) i
def cutAt := cut Form.I Relative.Lattice.meet (constant .meetAssoc) (constant .leSelf)

def maps (t : Form) := all Form.I fun i => arr (K i) (app t i)
def matching (p q : Form) := all Form.I fun i => eq (two p i (diag i)) (two q i (low i))
def segal (t : Form) := all Form.I fun i => TT.segal (app t i)
def short01 (p i f : Form) := trace Form.I TT.edge01 cutAt p i f
def short12 (q i f : Form) := trace Form.I TT.edge12 cutAt q i f
def clipped (i f : Form) := Relative.Shift.clippedEdge Form.I Relative.Lattice.meet TT.diagonal f i

def triangleData (p q i f : Form) :=
  Form.prod (short01 p i f) (Form.prod (short12 q i f) (clipped i f))
def triangles (t p q : Form) :=
  all Form.I fun i => sum (arr TT.simplex (app t i)) (triangleData p q i)

def statement :=
  all (arr Form.I (U 0)) fun t => arr (segal t)
  (all (maps t) fun p => all (maps t) fun q => arr (matching p q) (triangles t p q))

def withMeet := evaluate (Relative.Lattice.base (shift 0 family)) (.basic .meetAssoc) (.basic .meetComm)
def withJoin := evaluate withMeet (.basic .joinComm) (.basic .meetAbsorb)
def operation := evaluate withJoin meetH Relative.Shift.packed

theorem result (Γ : Env) : Judges Γ operation (statement 0) := by
  have v : Judges Γ (shift 0 family) (directType 0) := familyDirect.closed 0 Γ
  have h := (((((((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  have t := (((h.app (.basic .leSelf)).app (.basic .join)).app (.basic .meetAssoc)).app
    (.basic .meetComm)
  exact (((t.app (.basic .joinComm)).app (.basic .meetAbsorb)).app (meetHTyped Γ)).app
    (Relative.Shift.packedResult Γ)

end RSTT.FlatParameters.Derivation.CutComposition
