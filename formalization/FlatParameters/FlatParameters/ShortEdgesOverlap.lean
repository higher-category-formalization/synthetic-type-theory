import FlatParameters.ShortEdgesFrame

/-! An overlap for the two varying legs. The upper leg is
transported along the first coordinate. Both transports compute at
the common vertex. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

namespace Frame
variable (d : Frame)

def plane (a : Form) := lam d.i fun i => const d.i (app a i)
def upper (a g i j : Form) := Relative.up d.i d.e (d.plane a) g i j
def bottom (a f i j : Form) := Relative.across d.i d.b (d.plane a) f i j
def overlap (a f g : Form) := all d.i fun i => all d.i fun j =>
    agree (eq i d.e) (eq j d.b) (d.upper a g i j) (d.bottom a f i j)
def reverse (a f g p : Form) := Seam.reverseAt (app a d.e) (app f d.e) (app g d.b) p
def agreement (a f g p : Form) := Form.sum (d.overlap a f g) fun h =>
  eq (four h d.e d.b (refl d.e) (refl d.b)) (d.reverse a f g p)
end Frame

def overlapProof := cases lam fun d a f g p =>
  let t := six Relative.overlap d.i d.b d.e (d.plane a) f g
  let q := d.reverse a f g p
  let h := lam d.i fun i => lam d.i fun j => lam (eq i d.e) fun v => lam (eq j d.b) fun w =>
    five t q i (back 0 d.i i d.e v) j (back 0 d.i j d.b w)
  pair (d.agreement a f g p) h (refl q)

def overlapType := cases all fun d a f g p => d.agreement a f g p
theorem overlapChecked : Every .empty (overlapProof 0) (overlapType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.ShortEdges
