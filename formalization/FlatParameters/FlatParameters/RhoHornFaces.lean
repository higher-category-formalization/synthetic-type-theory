import FlatParameters.RhoHorn

/-! The two outgoing edges of a base triangle and the path comparing the two proofs at their meeting point. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback

structure Frame where
  i : Form
  b : Form
  m : Form
  low : Form
  refl : Form
  unique : Form

namespace Frame

def delta (d : Frame) := Horn.tri d.i d.m
def corner (d : Frame) := ord d.m d.b d.b
def atCoord (d : Frame) (i j p : Form) :=
  pair d.delta i (pair (Form.sum d.i fun t => ord d.m t i) j p)
def base (d : Frame) (f : Form) := lam d.i fun j => app f (d.atCoord j d.b (app d.low j))
def diag (d : Frame) (f : Form) := lam d.i fun j => app f (d.atCoord j j (app d.refl j))
def center (d : Frame) (f : Form) := lam d.corner fun u => app f (d.atCoord d.b d.b u)
def common (d : Frame) := four d.unique d.b d.b (app d.low d.b) (app d.refl d.b)
def path (d : Frame) (f : Form) := ap (d.center f) d.common
def faces (d : Frame) (x f : Form) :=
  let a := arr d.i x
  let e := startAt d.i d.b x
  record a a e e (d.base f) (d.diag f) (d.path f)
def restriction (d : Frame) (x : Form) := lam (arr d.delta x) (d.faces x)
def baseHorn (d : Frame) (x : Form) := horn d.i d.b x
def display (d : Frame) (x a : Form) := family d.i d.b x a

end Frame
def shape (bind : Disjunction.Binder) (body : Frame → Form) :=
  bind (U 0) fun i => bind i fun b => bind (Geometry.op i) fun m =>
  bind (lowerBound i b m) fun v => bind (reflexive i m) fun r =>
  bind (unique i m) fun h => body ⟨i,b,m,v,r,h⟩
def baseEdges (n : Nat) := shape lam fun d => lam (U n) d.restriction
def baseEdgesType (n : Nat) := shape all fun d => all (U n) fun x =>
  arr (arr d.delta x) (d.baseHorn x)

theorem edgesChecked0 : Every .empty (baseEdges 0 0) (baseEdgesType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem edgesChecked1 : Every .empty (baseEdges 1 0) (baseEdgesType 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
