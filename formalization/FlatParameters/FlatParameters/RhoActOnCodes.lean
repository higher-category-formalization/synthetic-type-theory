import FlatParameters.RhoPointMarker

/-! A path of codes acts on the full pullback with its fixed first edge. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Action
def preimage (c d r i w : Form) := Form.sum c fun z => eq (app d (app i z)) (app r w)
def firstEdge (c i e u : Form) := all c fun a => eq (app e (app i a)) u
def data (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form) :=
  bind (U n) fun b => bind (U n) fun s => bind (U n) fun t => bind (U n) fun l =>
  bind (arr s b) fun d => bind (arr t b) fun r => bind (arr s l) fun e =>
  bind (U n) fun c => bind (arr c s) fun i => bind t fun w => bind l fun u =>
  bind (firstEdge c i e u) fun k =>
  bind (preimage c d r i w) fun x => bind (preimage c d r i w) fun y =>
  bind (eq x y) fun a => bind l fun m => bind (eq u m) (body b s t l d r e c i w u k x y a m)
def pack (n : Nat) (s t l d r e c i w u k m p : Form) :=
  lam (preimage c d r i w) fun z =>
  let v := app i (fst z)
  let point := pair (pull s t d r) w (pair (Form.fiber s d (app r w)) v (snd z))
  let h := app (Literal.motion n l (app e v) u (app k (fst z)) m) p
  pair (Literal.fixedAt (pull s t d r) (labeled s t d r e) m) point h
def act (n : Nat) := data n lam fun _ s t l d r e c i w u k _ _ a m p =>
  ap (pack n s t l d r e c i w u k m p) a
def answer (n : Nat) (s t l d r e c i w u k x y : Form) :=
  all l fun m => all (eq u m) fun p =>
  let op := pack n s t l d r e c i w u k m p
  eq (app op x) (app op y)
def law (n : Nat) := data n all fun _ s t l d r e c i w u k x y _ m p =>
  let op := pack n s t l d r e c i w u k m p
  eq (app op x) (app op y)
theorem actChecked0 : Every .empty (act 0 0) (law 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem actChecked1 : Every .empty (act 1 0) (law 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Action
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
