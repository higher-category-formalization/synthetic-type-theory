import FlatParameters.RhoHornFaces

/-! Change the old corner law to the displayed horn law. Only the path at the common vertex changes. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback

def newCorner (s t y k l r p : Form) := lam (edges s t k r) fun z =>
  let u := fst z
  let v := fst (snd z)
  record s t l r u v (app (Literal.motion 0 y (app l u) (app k u) (app p u) (app r v))
    (snd (snd z)))
def replaceType := all (U 0) fun s => all (U 0) fun t => all (U 0) fun y =>
  all (arr s y) fun k => all (arr s y) fun l => all (arr t y) fun r =>
  all (all s fun u => eq (app l u) (app k u)) fun p =>
  isEquiv (edges s t k r) (edges s t l r) (newCorner s t y k l r p)
theorem replaceTyped (Γ : Env) : Judges Γ corner (replaceType 0) := cornerReady Γ

namespace Frame
def start (d : Frame) (a f : Form) := sectionsAt d.i a (d.base f)
def final (d : Frame) (a f : Form) := sectionsAt d.i a (d.diag f)
def endpoint (d : Frame) (a f : Form) := app a (app (d.diag f) d.b)
def marked (d : Frame) (k a f : Form) :=
  five k d.corner (compose d.corner a (d.center f)) (app d.low d.b) (app d.refl d.b) d.common
def orig (d : Frame) (k a f : Form) := lam (d.start a f) fun s =>
  app (fst (d.marked k a f)) (app s d.b)
def actual (d : Frame) (x a f : Form) := moveAt d.i d.b x a (d.base f) (d.diag f) (d.path f)
def last (d : Frame) (a f : Form) := finalAt d.i d.b a (d.diag f)
def old (d : Frame) (k a f : Form) :=
  edges (d.start a f) (d.final a f) (d.orig k a f) (d.last a f)
def updated (d : Frame) (x a f : Form) :=
  edges (d.start a f) (d.final a f) (d.actual x a f) (d.last a f)
def comparison (d : Frame) (j x a f : Form) :=
  let q := four j d.corner x a (d.center f)
  lam (d.start a f) fun s => four q (app d.low d.b) (app d.refl d.b) d.common (app s d.b)
def operation (d : Frame) (k j x a f : Form) :=
  newCorner (d.start a f) (d.final a f) (d.endpoint a f) (d.orig k a f)
    (d.actual x a f) (d.last a f) (d.comparison j x a f)
def step (d : Frame) (op k j x a f : Form) :=
  let p := four op (d.start a f) (d.final a f) (d.endpoint a f) (d.orig k a f)
  three p (d.actual x a f) (d.last a f) (d.comparison j x a f)
end Frame

def data (n : Nat) (bind : Disjunction.Binder)
    (body : Frame → Form → Form → Form → Form → Form → Form) :=
  shape bind fun d => bind Triangular.compareType fun k => bind (turnType n k) fun j =>
  bind (U n) fun x => bind (arr x (U 0)) fun a => bind (arr d.delta x) (body d k j x a)

def step (n : Nat) := lam replaceType fun op =>
  data n lam fun d k j x a f => d.step op k j x a f
def stepType (n : Nat) := data n all fun d k j x a f =>
  isEquiv (d.old k a f) (d.updated x a f) (d.operation k j x a f)
def stepArgs (n : Nat) := arr replaceType (stepType n)
theorem stepChecked0 : Every .empty (step 0 0) (stepArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem stepChecked1 : Every .empty (step 1 0) (stepArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)
def oneBoundary (n : Nat) := Expr.two .app (step n 0) corner
theorem stepReady0 (Γ : Env) : Judges Γ (oneBoundary 0) (stepType 0 0) :=
  (stepChecked0.closed 0 Γ).app (replaceTyped Γ)
theorem stepReady1 (Γ : Env) : Judges Γ (oneBoundary 1) (stepType 1 0) :=
  (stepChecked1.closed 0 Γ).app (replaceTyped Γ)

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
