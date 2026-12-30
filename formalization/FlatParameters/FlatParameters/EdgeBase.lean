import FlatParameters.EdgeCurrying
import FlatParameters.MatchingDiagonal
import FlatParameters.FixedHorn

/-! Mark the bottom of a triangle in a square of small types.
Recover a curried section together with a path at each point of
that side. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame setup applyFrame)
open Promotion
open Matching (maps values base zero)
def square (d : Frame) (a : Form) := all d.i fun i => all d.i (app (app a i))
def onShape (d : Frame) (a : Form) := lam d.source fun z => two a (fst z) (fst (snd z))
def terms (d : Frame) (a x : Form) := all d.source fun z =>
  mark (zero d z) (two a (fst z) (fst (snd z))) (two x (fst z) (fst (snd z)))
def triangles (d : Frame) (a : Form) := Geometry.pathSystem d.i d.m a
def edge (d : Frame) (a : Form) := Geometry.bottom d.i d.b a
def diag (d : Frame) (a : Form) := Geometry.diagonal d.i a
def side (d : Frame) (a x : Form) := Form.sum (triangles d a) fun t =>
  eq (d.first t) (edge d x)
def tagged (d : Frame) (a x : Form) := Form.sum (triangles d a) fun t =>
  Relative.links d.i (d.first t) (edge d x)
def pointed (d : Frame) (a x : Form) := Matching.pointed d (diag d a) (diag d x)
def along (d : Frame) (a x : Form) := Matching.alongLine d (diag d a) (diag d x)
def includeMark (d : Frame) (a x : Form) := lam (terms d a x) fun w =>
  pair (tagged d a x) (d.curry (values d.source w))
    (lam d.i fun i => app (snd (app w (base d i))) (refl d.b))
def fromPath (d : Frame) (a x : Form) := lam (side d a x) fun z =>
  pair (tagged d a x) (fst z)
    (app (Relative.pointwise d.i (edge d a) (d.first (fst z)) (edge d x)) (snd z))
def pointMap (d : Frame) (a x : Form) := Matching.pointedMap d (diag d a) (diag d x)
def delta (d : Frame) (r a x : Form) := lam (terms d a x) (slice d.i (Matching.diag d r))
def inputs (k : Disjunction.Binder) (body : Frame → Form → Form → Form) :=
  ShortEdges.setup k fun d => k (Geometry.domain d.i) fun a => k (square d a) (body d a)

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
