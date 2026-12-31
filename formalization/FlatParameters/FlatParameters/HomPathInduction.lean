import FlatParameters.HomMixedStrong
import FlatParameters.RelativeRestriction
import FlatParameters.RelativeGridLaws

/-! Pointwise path induction along a restriction into a large function
type. The small case reuses the existing derivation. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
open Relative (links boundary)
namespace Induct

def inductionRule (n : Nat) :=
  all (U n) fun x => all (U n) fun y => all (arr x y) fun f =>
  arr (isEquiv x y f) (all x fun t =>
  all (all x fun u => arr (Relative.atImage f t u) (U n)) fun m =>
  arr (two m t (refl (app f t))) (all x fun u => all (Relative.atImage f t u) (two m u)))

def descent (n : Nat) :=
  all (U n) fun x => all (U n) fun y => all (arr x y) fun f =>
  arr (isEquiv x y f) (all (arr y (U n)) fun m =>
  arr (all x fun i => app m (app f i)) (all y (app m)))

def pointwise (n : Nat) (a d f g : Form) :=
  let t := all a (app d)
  lam (eq f g) fun p => carry n t (lam t (links a f)) f (Relative.pointed a f) g p
def strong (n : Nat) := all (U 0) fun a => all (arr a (U n)) fun d =>
  let t := all a (app d)
  all t fun f => all t fun g =>
    isEquiv (eq f g) (links a f g) (pointwise n a d f g)

def comparison (n : Nat) (a t r f g : Form) :=
  pointwise n a (const a t) (app r f) (app r g)
def args (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U n) fun t => bind (U n) fun x =>
  bind (arr x (arr a t)) fun r => bind (isEquiv x (arr a t) r) fun e =>
  bind (all x fun f => all x fun g => arr (boundary a r f g) (U n)) fun m =>
  bind (all x fun g => three m g g (Relative.pointed a (app r g))) fun v =>
  bind x fun f => bind x (body a t x r e m v f)

def fromPath := lam (inductionRule 1) fun k =>
  args 1 lam fun a t x r e m v f g =>
    let d := lam x fun h => lam (Relative.atImage r g h) fun p =>
      three m h g (app (comparison 1 a t r h g) p)
    two (six k x (arr a t) r e g d) (app v g) f

def pathType := args 1 all fun a t _ r _ m _ f g =>
  all (Relative.atImage r g f) fun p => three m f g (app (comparison 1 a t r f g) p)

theorem pathChecked : Every .empty (fromPath 0) (arr (inductionRule 1) pathType 0) :=
  validate (by unfold accepts; decide +kernel)
def pathOp := Expr.two .app (fromPath 0) (shift 1 (Relative.eqInd 0))
theorem pathTyped (Γ : Env) : Judges Γ pathOp (pathType 0) :=
  (pathChecked.closed 0 Γ).app (Relative.eqIndChecked.closed 1 Γ)

def fromHom :=
  lam (strong 1) fun d => lam pathType fun k => lam (descent 1) fun b =>
  args 1 lam fun a t x r e m v f g =>
    let u := comparison 1 a t r f g
    let s := four d a (const a t) (app r f) (app r g)
    let i := three (six k a t x r e m) v f g
    six b (Relative.atImage r g f) (boundary a r f g) u s (two m f g) i
def homType (n : Nat) := args n all fun a _ _ r _ m _ f g =>
  all (boundary a r f g) (three m f g)
def homInputs := arr (strong 1) (arr pathType (arr (descent 1) (homType 1)))
theorem homChecked : Every .empty (fromHom 0) (homInputs 0) :=
  validate (by unfold accepts; decide +kernel)
def homOp (n : Nat) := if n = 0 then Relative.homOp else
  Expr.two .app (evaluate (fromHom 0) Large.strongOp pathOp) (shift 1 (Seam.descent 0))
theorem homTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (homOp n) (homType n 0) := by
  rcases hn with rfl | rfl
  · exact Relative.homReady.closed 0 Γ
  · have t : Judges Γ (fromHom 0) (homInputs 0) := homChecked.closed 0 Γ
    exact ((t.app (Large.strongTyped Γ)).app (pathTyped Γ)).app (Seam.descentChecked.closed 1 Γ)

end Induct
end RSTT.FlatParameters.Derivation.HomLocality
