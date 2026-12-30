import FlatParameters.MatchingEndpoint
import FlatParameters.MatchingOrigin
import FlatParameters.RelativeGlueRows

/-! The family of values marked on the lower edge and its
restriction along the diagonal. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def plane (d : Frame) (a f : Form) := lam d.source fun z =>
  Form.sum (app a (fst z)) fun v => arr (zero d z) (eq v (app f (fst z)))
def sectionsOf (d : Frame) (a f : Form) := all d.source fun z =>
  Form.sum (app a (fst z)) fun v => arr (zero d z) (eq v (app f (fst z)))
def reflexive (d : Frame) := all d.i fun i => Horn.ord d.m i i
def diag (d : Frame) (h : Form) := lam d.i fun i => Horn.atPoint d.i d.m i i (app h i)
def line (d : Frame) (a f : Form) := lam d.i fun i =>
  Form.sum (app a i) fun v => arr (eq i d.b) (eq v (app f i))
def alongLine (d : Frame) (a f : Form) := all d.i fun i =>
  Form.sum (app a i) fun v => arr (eq i d.b) (eq v (app f i))
def restrict (d : Frame) (h a f : Form) := lam (sectionsOf d a f) (RelativeGluing.slice d.i (diag d h))
def test (d : Frame) (h a f : Form) := isEquiv (sectionsOf d a f) (alongLine d a f) (restrict d h a f)
def tagged (d : Frame) (a f : Form) := Form.sum (d.triangles a) fun t =>
  Relative.links d.i (d.first t) f
def pointed (d : Frame) (a f : Form) := Form.sum (d.sectionOf a) fun g =>
  eq (app g d.b) (app f d.b)
def standard (d : Frame) (a f : Form) := Form.sum (d.triangles a) fun t => eq (d.first t) f

def taggedMap (d : Frame) (a f : Form) := lam (sectionsOf d a f) fun w =>
  pair (tagged d a f) (d.curry (values d.source w))
    (lam d.i fun i => app (snd (app w (base d i))) (refl d.b))
def pointedMap (d : Frame) (a f : Form) := lam (alongLine d a f) fun w =>
  pair (pointed d a f) (values d.i w) (app (snd (app w d.b)) (refl d.b))

def familyParams (k : Disjunction.Binder) (body : Frame → Form → Form → Form) :=
  setup k fun d => k (arr d.i (U 0)) fun a => k (d.sectionOf a) (body d a)

def lineParams (k : Disjunction.Binder) (body : Frame → Form → Form → Form → Form) :=
  setup k fun d => k (reflexive d) fun h => k (arr d.i (U 0)) fun a => k (d.sectionOf a) (body d h a)

end RSTT.FlatParameters.Derivation.Matching

namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form

def matchSlice (a f : Form) := lam TT.simplex fun z =>
  Form.sum (app a (fst z)) fun v => arr (eq (fst (snd z)) lo) (eq v (app f (fst z)))
def diagonalTest (a f : Form) := orth I TT.simplex TT.diagonal (matchSlice a f)
def diagonalRule := all (arr I (U 0)) fun a => all (TT.dsections a) fun f =>
  arr (TT.localEdge a f) (diagonalTest a f)
def localRule := all (arr I (U 0)) fun a => all (TT.dsections a) fun f =>
  arr (diagonalTest a f) (TT.localEdge a f)

end RSTT.FlatParameters.Derivation.RelativeGluing
