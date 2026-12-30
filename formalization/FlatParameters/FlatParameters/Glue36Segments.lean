import FlatParameters.Glue36Slide

/-! Apply the moving square to the join segment from k to 1 and the meet segment from 0 to k. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Segments
open Slide (movement)
open Relative.Lattice (comm bottomJoin topJoin)
def settings (top : Bool) (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.Lattice.op i) fun j =>
  k (comm i j) fun c => k (if top then bottomJoin i b j else Horn.lowerBound i b j) fun l =>
  k (if top then topJoin i e j else Horn.upperBound i e j) fun r =>
  k (Relative.isSet i) (f i b e j c l r)
def main (n : Nat) (i b e : Form) (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (GlueLift.mapType i) fun m => k (U n) fun x => k (arrow (product x i)) fun a =>
  k (Surface.result i b e m (product x i) a) fun d =>
  k (Surface.lifts i b m (product x i) a) fun w => k (arr i x) fun v =>
  k (arr i i) (f m x a d w v)
def edge (i x a v k : Form) :=
  lam i fun j => app a (pair (product x i) (app v j) (app k j))
def side (i x a v b : Form) := lam i fun j => app a (pair (product x i) (app v j) b)
def effect (i m v k u z p : Form) :=
  all (rows i u) fun t => arr (two m u t) (two m z (pushUp i p v k t))
def rule (n : Nat) (top : Bool) := settings top all fun i b e j c l r _ =>
  main n i b e all fun m x a _ w v k =>
    if top then
      let p := lam x fun u => along i b e j c l r (Slide.point i x a u) (movement i b e x a w u)
      effect i m v k (edge i x a v k) (side i x a v e) p
    else
      let p := lam x fun u => rise i b e j c l r (Slide.point i x a u) (movement i b e x a w u)
      effect i m v k (side i x a v b) (edge i x a v k) p
def proof (n : Nat) (top : Bool) := lam (Slide.rule n) fun h =>
  settings top lam fun i b e j c l r s =>
  main n i b e lam fun m x a d w v k =>
    let t := lam i fun u => segment i j (app k u)
    let test := five (six h i b e s m x) a d w v t
    if top then four test k (const i e)
      (lam i fun u => startAt i b j c l (app k u)) (lam i fun u => endAt i e j c r (app k u))
    else four test (const i b) k (lam i fun u => meetStart i b j c l (app k u))
      (lam i fun u => app r (app k u))
def args (n : Nat) (top : Bool) := arr (Slide.rule n) (rule n top)
theorem checked00 : Every .empty (proof 0 false 0) (args 0 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked01 : Every .empty (proof 0 true 0) (args 0 true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked10 : Every .empty (proof 1 false 0) (args 1 false 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked11 : Every .empty (proof 1 true 0) (args 1 true 0) :=
  validate (by unfold accepts; decide +kernel)
def op (n : Nat) (top : Bool) := Expr.two .app (proof n top 0) (Slide.op n)
theorem ready (n : Nat) (hn : n = 0 ∨ n = 1) (top : Bool) :
    Every .empty (op n top) (rule n top 0) := by
  rcases hn with rfl|rfl <;> cases top
  · exact checked00.app Slide.ready0
  · exact checked01.app Slide.ready0
  · exact checked10.app Slide.ready1
  · exact checked11.app Slide.ready1
end Segments

end RSTT.FlatParameters.Derivation.Glue36
