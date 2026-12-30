import FlatParameters.RelativePatch
import FlatParameters.RelativeCorner
import FlatParameters.InnerTriangle
import FlatParameters.GluingCone
import FlatParameters.QinvRule

/-! The curried dependent triangle and its two short edges.
The corner includes the comparison of both order witnesses. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

structure Frame where
  i : Form
  b : Form
  e : Form
  m : Form
  s : Form
  v : Form
  w : Form
  r : Form

def setup (k : Disjunction.Binder) (body : Frame → Form) :=
  Horn.frame k fun i b e m s => k (Horn.lowerBound i b m) fun v =>
    k (Horn.upperBound i e m) fun w => k (Horn.unique i m) fun r =>
      body ⟨i,b,e,m,s,v,w,r⟩

def applyFrame (k : Form) (d : Frame) := two (six k d.i d.b d.e d.m d.s d.v) d.w d.r

namespace Frame
variable (d : Frame)

def source := Horn.tri d.i d.m
def horn := Horn.shape d.i d.b d.e d.m
def sectionOf (a : Form) := all d.i (app a)
def outgoing (a : Form) := arr d.i (app a d.e)
def rest (a f : Form) := Form.sum (d.outgoing a) fun g => eq (app f d.e) (app g d.b)
def rim (a : Form) := Form.sum (d.sectionOf a) (d.rest a)
def pack (a f g p : Form) := pair (d.rim a) f (pair (d.rest a f) g p)
def triangles (a : Form) := all d.i fun i => all d.i fun j => arr (Horn.ord d.m j i) (app a i)
def first (t : Form) := lam d.i fun i => three t i d.b (app d.v i)
def last (t : Form) := lam d.i fun j => three t d.e j (app d.w j)
def compare := four d.r d.b d.e (app d.v d.e) (app d.w d.b)
def corner (t : Form) := ap (two t d.e d.b) d.compare
def project (a : Form) := lam (d.triangles a) fun t =>
  d.pack a (d.first t) (d.last t) (d.corner t)

def family (a : Form) := lam d.source fun u => app a (fst u)
def full (a : Form) := all d.source (app (d.family a))
def partialSection (a : Form) := all d.horn fun z => app (d.family a) (fst z)
def res (a : Form) := lam (d.full a) fun f => lam d.horn fun z => app f (fst z)
def inner (a : Form) := isEquiv (d.full a) (d.partialSection a) (d.res a)
def uncurry (t : Form) := lam d.source fun z => three t (fst z) (fst (snd z)) (snd (snd z))
def curry (f : Form) := lam d.i fun i => lam d.i fun j =>
  lam (Horn.ord d.m j i) fun u => app f (Horn.atPoint d.i d.m i j u)

def law (a f g p t l h : Form) :=
  let x := app (d.first t) d.e
  let y := app (d.last t) d.b
  eq (chain 0 (app a d.e) x (app f d.e) (app g d.b) (app l d.e) p)
    (chain 0 (app a d.e) x y (app g d.b) (d.corner t) (app h d.b))
def lastProof (a f g p t l : Form) :=
  Form.sum (Relative.links d.i (d.last t) g) (d.law a f g p t l)
def boundary (a f g p t : Form) :=
  Form.sum (Relative.links d.i (d.first t) f) (d.lastProof a f g p t)
def lifted (a f g p : Form) := Form.sum (d.triangles a) (d.boundary a f g p)

end Frame

def cases (k : Disjunction.Binder)
    (body : Frame → Form → Form → Form → Form → Form) :=
  setup k fun d => k (arr d.i (U 0)) fun a => k (d.sectionOf a) fun f =>
    k (d.outgoing a) fun g => k (eq (app f d.e) (app g d.b)) (body d a f g)

def actual : Frame := ⟨I, lo, hi, constant .meet, constant .intervalSet,
  constant .botLe, constant .leTop, constant .orderUnique⟩

def pairing := actual.rim
def map := actual.project
def lower (a : Form) := Triangle.innerOn (lam TT.simplex fun t => app a (fst t))
def result := all (pow (U 0)) fun a => arr (lower a) (isEquiv (TT.dtriangle a) (pairing a) (map a))

theorem resultTyped (Γ : Env) : Judges Γ (result 0) (.univ 1) :=
  closed (TT.checked 125 (by decide +kernel)) Γ

theorem firstβ : Conv (fst (app (map (free 0)) (free 1)) 2)
    (fst (app (TT.toBoundary (free 0)) (free 1)) 2) :=
  .trans (.one .beta) (.trans .fst (.symm (.trans (.one .beta) .fst)))

end RSTT.FlatParameters.Derivation.ShortEdges
